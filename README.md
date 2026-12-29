# Erdős #282 — odd-greedy lengths for 7/b, b ≤ 10^9 (finite partial)

**Bottom line: NOT a complete solution. No emerald/diamond. Not prize-eligible**
(#282 has no Erdős prize attached; the general termination question remains open).
This is an exact finite census for one numerator.

## Exact claim

For every odd integer `b` with `11 ≤ b ≤ 1,000,000,000` and `gcd(b,7)=1`
(428,571,425 fractions), the odd-greedy Egyptian-fraction algorithm applied to
`7/b` terminates. The maximum number of terms is **35**, first attained
at `b = 55,752,817`. The full length histogram, first occurrences, and record
sequence are in `results/summary.txt` / `results/summary.json`:

- Records (b : terms): 11:5, 39:7, 65:9, 487:11, 1387:13, 1597:15, 2927:17, 33727:19, 46811:21, 271867:23, 1617713:25, 1851137:29, 9071369:31, 55752817:35
- Histogram (terms : count): 3:296,692,522, 5:73,301,943, 7:49,912,736, 9:5,165,354, 11:2,368,680, 13:650,883, 15:325,081, 17:86,702, 19:45,233, 21:16,474, 23:4,663, 25:755, 27:236, 29:149, 31:8, 33:3, 35:3

Lengths are odd, as they must be: reduced numerators alternate in parity and
the expansion starts at numerator 7 and ends at numerator 1.

## Problem and conventions

Erdős #282 (Stein's question, Erdős–Graham 1980 p.30): for `x=a/b∈(0,1)`,
`b` odd, repeatedly subtract the largest unit fraction `1/n` with `n` odd and
not used before. Does this always stop? Open in general.

Here `x=7/b≤7/11<2/3`. Below `2/3` the ordinary odd-greedy choices are
automatically strictly increasing, so the distinct-denominator rule never
binds and the two versions coincide (standard reduction; see EPAD report).
`b=9` (value `>2/3`) and multiples of 7 (not reduced) are excluded.

Prior finite work located (see `NOVELTY.md`): all reduced `a/b`, odd
`b<10^4` (EPAD); `5/b` to `2·10^9` and `6/b` to `3·10^9` claimed
2026-12-25 (EPAD PARTIAL, scans not rerun by reviewers). No exhaustive
numerator-7 scan was located; a negative search is not proof of priority,
and the gaps in `NOVELTY.md` apply.

## Method

Write a remainder in lowest terms as `a/B`, `B` odd. If `a=1` it is the final
term. Otherwise let `u` be the least odd integer `≥ B/a` and
`a' = a·u − B = (a − B) mod 2a ∈ [0,2a)`. If `a'=0` the expansion ends;
else with `g=gcd(a',B·u)` the next remainder is `(a'/g)/(B·u/g)`.
Denominators roughly square each step, so `B` is never formed; only the
numerator trajectory and residues of `B` are tracked. A tracker that cannot
determine `a'` or `g` from its residues flags the input instead of guessing.

**Dual composite-modulus tracker** (`track7` in `src/scan282.cpp`).
Two trackers keep `r ≡ B (mod M)`, `M | M0`, with
`M0(A)=2^11·3^8·5^5·7^4·11·13·17·19`,
`M0(B)=2^6·3^4·5·7·11^3·13^2·17^2·19·23·29·31`.
If `2a | M` then `a'` is read off from `r mod 2a`. From `a·u = B+a'`,
`u` is determined modulo `M1=M/gcd(a,M)` by solving the congruence
`a·u ≡ r+a' (mod M)`. For each odd prime `q^v ‖ a'`, `v_q(B)` and `v_q(u)`
are read from the residues capped at `v+1` (a residue `0 mod q^e` with
`e≤v` only gives a lower bound; if the capped values do not determine
`min(v, v_q(B)+v_q(u))` in either tracker, the input is flagged).
Then `B' = B·u/g` is determined modulo `M2=M1/gcd(g,M1)` by solving
`g·B' ≡ (r mod M1)·u (mod M1)`, and the invariant is restored with `M:=M2`.

**Prime-power slot tracker** (`track7_slot`, fallback and second
implementation). For each prime `p` in a tier (core `p≤61`, extended
`p≤397`, full `p≤20011`) keep `r_p ≡ B (mod p^e)`, `e` maximal with
`p^e<4·10^18` initially, decreasing by `v_p(a)+v_p(g)` per step.
`B mod 2a` is assembled by CRT from prime-power residues; valuations for
`g` are capped as above, with `u mod p^(e−v_p(a))` obtained from
`(B+a')/a`. The slot update uses `u mod p^(e−v_p(a)−v_p(g)+v_p(g))` from
`B+a'` modulo `p^e`, multiplies by `B`, and divides by `g`, giving
`B' mod p^(e−v_p(a)−v_p(g))`. Insufficient precision or a prime factor
outside the tier flags the input to the next tier.

Scan: 40 checkpointed chunks of `2.5·10^7` (`src/run_scan.sh`, `nice -n 10`,
4 OpenMP threads, deterministic merge in `src/merge.py`).
Dual-flagged inputs: 3,074,995; all resolved by slot tiers;
unresolved: 0.

## Verification

- Exact big-integer expansion agrees with the C++ dump (length and full
  numerator trajectory) for every valid `b≤20000` (8567 fractions).
- Independent slot-only scan (`--slot-scan`, core tier + extended/full
  fallback) agrees with the dual scan on histogram, first occurrences,
  maximum, and valid count for `b≤10^8` (see `logs/`).
- `src/verify.py` (stdlib only): exact-vs-dump, an independently coded
  Python slot tracker vs exact arithmetic and replaying every record,
  summary consistency, and negative controls (parity-broken tracker
  disagrees on >100 small cases; tampered histogram and tampered record
  are rejected).
- Clean-copy test: fresh copy, compile, small scan + verify PASS
  (see `logs/clean-copy.log`).
- `SHA256SUMS` covers the published tree (except itself).

This does not prove termination for any `b>10^9`, any other numerator, or
the general problem. The maximum 35 is a maximum over the stated
finite range only, not a bound in general (constructed examples with
arbitrarily long expansions are known, e.g. `3/(N!−1)`).

## Reproduce

```sh
g++ -O3 -march=native -fopenmp -o scan282 src/scan282.cpp
./scan282 --one 9071369          # dual tracker, one b
./scan282 --slot-one 9071369     # slot tracker, one b
bash src/run_scan.sh dual 11 1000000000 25000000 chunk   # checkpointed
python3 src/merge.py
bash src/run_scan.sh slot 11 100000000 25000000 slotchunk
python3 src/verify.py
sha256sum -c SHA256SUMS
```

## Authorship and disclosure

Signed: David Balsa <davidbp87@gmail.com>. Publication consent: yes.
This work was produced with Muse (Meta) Spark 1.3. David Balsa authorized
the work and its publication but did not personally check the mathematics.
No peer review. Finite computational partial result only; not a complete
solution of Erdős #282 and not prize-eligible.
