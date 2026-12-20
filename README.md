# rattle-cidr

[![verify](https://github.com/telotonet/rattle-cidr/actions/workflows/verify.yml/badge.svg)](https://github.com/telotonet/rattle-cidr/actions/workflows/verify.yml)

IPv4 CIDR prefixes (`10.0.0.0/8`) and a longest-prefix-match table, written in Rattle with
machine-checked contracts: parsing from text, membership, overlap, and a table whose lookup is
proved to return a matching entry of maximal prefix length.

This is an unofficial library. It is not affiliated with or endorsed by Anthropic. Rattle is a
research preview; this crate was checked against upstream commit `3237c14`.

## API

```rattle
pub struct Cidr { .. }            // Copy

impl Cidr {
    pub fn parse(text: &[u8]) -> Option<Cidr>          // "a.b.c.d/len"
    pub fn new(addr: u32, len: u8) -> Option<Cidr>     // clears the bits below len; None if len > 32
    pub fn addr(&self) -> u32                          // first address of the block
    pub fn len(&self) -> u8                            // 0 to 32
    pub fn contains(&self, x: u32) -> bool
    pub fn overlaps(&self, other: &Cidr) -> bool
}

pub struct Table { .. }           // entries (Cidr, u32)

impl Table {
    pub fn new() -> Table
    pub fn len(&self) -> usize
    pub fn insert(&mut self, prefix: Cidr, value: u32)
    pub fn lookup(&self, x: u32) -> Option<u32>
    pub fn lookup_entry(&self, x: u32) -> Option<(Cidr, u32)>
}
```

Addresses are `u32` in the usual big-endian reading: `10.1.2.3` is `0x0A010203`.

```rattle
let mut table = Table::new();
match (Cidr::parse(b"0.0.0.0/0"), Cidr::parse(b"10.0.0.0/8")) {
    (Some(all), Some(ten)) => {
        table.insert(all, 1);
        table.insert(ten, 2);
    }
    _ => {}
}
assert!(matches!(table.lookup(0x0A010203), Some(2)));
```

## What is proved

Every function is `#[total]`: it never panics, never overflows, never indexes out of bounds and
always returns. The build checks this with no axioms, no unproved module and no foreign code.

Contracts see a `Cidr` as a `Prefix`, a record of `addr` and `len`, and a `Table` as its list of
entries, a `List (Prefix × ℕ)`. The definitions are in [`specs/Lib.antt`](specs/Lib.antt):

```antt
block len = 2 ^ (32 - len)                                 -- addresses in a prefix of length len
member p x = eqb (x / block p.len) (p.addr / block p.len)  -- x agrees with p.addr on the top p.len bits
network a len = a / block len * block len
make a len = cond (leb len 32) (Some (prefix (network a len) len)) None
shorter p q = cond (ltb p.len q.len) p.len q.len
overlap p q = eqb (p.addr / block (shorter p q)) (q.addr / block (shorter p q))
matches x e = member e.0 x
```

**The invariant of `Cidr`.** The length is at most 32 and the address has no bit set below it:

```rattle
ghost valid: { (len ≤ 32) × (addr % specs.block len ≡ 0) },
```

**Membership matches the arithmetic spec**, and overlap is exactly "some address is in both":

```rattle
pub fn new(addr: u32, len: u8) -> Option<Cidr>
    ensures { result ≡ specs.make addr len }

pub fn contains(&self, x: u32) -> bool
    ensures { result ≡ specs.member self.now x }

pub fn overlaps(&self, other: &Cidr) -> bool
    ensures { result ≡ specs.overlap self.now other.now }
    ensures common {
        result ≡ true → (x : ℕ) × (x < 2 ^ 32) × (specs.member self.now x ≡ true)
          × (specs.member other.now x ≡ true)
    }
    ensures apart {
        result ≡ false → (x : ℕ) → specs.member self.now x ≡ true → specs.member other.now x ≡ false
    }
```

**Longest-prefix match.** `lookup_entry` returns an entry of the table whose prefix holds `x`,
and no entry whose prefix holds `x` is longer. If it returns `None`, no entry holds `x`:

```rattle
pub fn lookup_entry(&self, x: u32) -> Option<(Cidr, u32)>
    ensures { result ≡ specs.best x self.now }
    ensures found {
        (e : specs.Prefix × ℕ) → result ≡ Some e →
          specs.In e self.now × (specs.matches x e ≡ true)
          × ((f : specs.Prefix × ℕ) → specs.In f self.now → specs.matches x f ≡ true → f.0.len ≤ e.0.len)
    }
    ensures missing {
        result ≡ None → (f : specs.Prefix × ℕ) → specs.In f self.now → specs.matches x f ≡ false
    }

pub fn lookup(&self, x: u32) -> Option<u32>
    ensures { result ≡ specs.value_of (specs.best x self.now) }

pub fn insert(&mut self, prefix: Cidr, value: u32)
    ensures { self.new ≡ self.old ++ [ (prefix, value) ] }
```

`specs.best` also fixes which entry wins a tie between equally long prefixes: the one inserted
last, so inserting the same prefix again replaces its value.

**Parsing.** `parse` accepts exactly the texts that `specs.parse` accepts, and gives the same
prefix:

```rattle
pub fn parse(text: &[u8]) -> Option<Cidr>
    ensures { result ≡ specs.parse text.now }
```

`specs.parse` reads the bytes with a small state machine (`step`, `run` and `finish` in the
specs): four decimal octets of one to three digits, with no leading zero and none above 255,
separated by dots, then `/` and a length of at most 32, also with no leading zero. A prefix
whose address has a bit set below its length, such as `10.0.0.1/8`, is refused, as is any other
byte, including spaces.

The lemmas behind the contracts are in [`proofs/Facts.antt`](proofs/Facts.antt): `split` relates
blocks of two lengths, `member_overlap` shows that a shared address forces `overlap`, and
`best_found` and `best_missing` show the two properties of `best` by induction on the table.

**Tests.** The `#[test]` functions are also `#[total]`, so each `assert!` in them is proved at
build time, not only run. They pin concrete vectors: `parse(b"192.168.0.0/16")` is
`192.168.0.0` with length 16 and holds `192.168.1.1` but not `192.169.0.0`; `10.0.0.1/8`,
`256.0.0.0/8`, `1.2.3/24`, `01.2.3.4/32` and `1.2.3.4/33` are refused; `new(10.11.12.13, 8)` is
`10.0.0.0/8`, which overlaps `10.1.0.0/16` and not `11.0.0.0/8`; and a table with `0.0.0.0/0`,
`10.0.0.0/8` and `10.1.0.0/16` sends `10.1.2.3`, `10.2.0.0` and `11.0.0.0` to the right values.

## What is not proved, and limits

- `specs.parse` is a byte-level state machine, written close to the code. It is not proved
  equal to a grammar-level definition (such as "split at `/`, then at `.`"); the proved test
  vectors are the evidence that it reads the usual notation. There is no formatter, so no
  round-trip property either.
- Cost. `lookup` scans every entry, so it is O(n) in the size of the table; it is not a trie.
  `insert` never removes an old entry with the same prefix, it only shadows it. Nothing about
  time or memory use is proved.
- IPv6 is not supported.
- Running out of memory aborts the process (as everywhere in Rattle); contracts don't rule it
  out.

## Using it

Rattle has no package manager yet, so depend on this repository as a Bazel module. You need a checkout of [anthropics/rattle](https://github.com/anthropics/rattle) at commit `3237c14`.

```starlark
# MODULE.bazel
bazel_dep(name = "rattle")
local_path_override(module_name = "rattle", path = "/path/to/rattle/rattle")

bazel_dep(name = "rattle_cidr")
git_override(module_name = "rattle_cidr", remote = "https://github.com/telotonet/rattle-cidr.git", branch = "main")
```

```starlark
# BUILD.bazel
load("@rattle//bazel:rules.bzl", "rattle_library")

rattle_library(name = "mine", deps = ["@rattle//library/std", "@rattle_cidr//:cidr"])
```

To check every proof in this repository on its own:

```sh
bazel build --override_module=rattle=/path/to/rattle/rattle //:cidr
```

CI does the same on each push, using a community-built toolchain image (see `.github/workflows/verify.yml`).

## License

Apache-2.0, see [LICENSE](LICENSE).
