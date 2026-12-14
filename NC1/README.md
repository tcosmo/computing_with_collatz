# Collatz prediction is NC¹-hard, in Rocq

Formalisation of the construction from the blog post
[Collatz prediction is NC¹-hard](https://tristan.st/blog/computing_with_collatz).

For every finite list of even permutations of five points, including
the empty list, `pack_seed_correct` proves that the packed seed has
exactly L = 59m + 6 bits. After L shortcut Collatz steps its value is
an even nonnegative integer plus the offset of G(0). If G(0) is 0 or 1,
the parity of that iterate equals G(0).

## Build

Tested with Rocq 9.1.1, rocq-stdlib 9.0.0 and rocq-mathcomp-fingroup
2.4.0 (with rocq-mathcomp-ssreflect 2.4.0). In an opam switch with
these packages, run

```sh
make
make check
```

The build only needs the Rocq sources. The check target additionally
uses Python 3 to compare the constants with the local CSV and runs
`rocq check` recursively on the compiled development. Neither command
requires network access. The proof ends with
`Print Assumptions pack_seed_correct.` and Rocq reports
`Closed under the global context`.

## Reading the development

* [Statement.v](Statement.v) contains the definitions and the full theorem
  as a closed proposition named `pack_seed_statement`. The table is fixed
  in the encoder. The product acts on a state by applying the list from
  head to tail. Integers use Z so modular subtraction works when a < w.
  The bit-length test uses the equivalent interval [2^(L−1), 2^L).
* [Constants.v](Constants.v) contains the 60 hardcoded rows from the
  [published CSV](https://tristan.st/computing_with_collatz/a5-constants.csv).
  The downloaded copy is [a5-constants.csv](a5-constants.csv).
  Run `python3 gen.py` to regenerate the data file.
* [Proofs.v](Proofs.v) proves `Theorem pack_seed_correct : pack_seed_statement`.
  It also checks the empty list and a two-block example whose reversed
  product has a different image of 0.

[MathComp defines the alternating group](https://math-comp.github.io/htmldoc_2_2_0/mathcomp.solvable.alt.html)
as the kernel of its sign morphism. The development uses the subtype
of MathComp's `'S_5` satisfying `odd_perm g = false`. This directly uses
the sign and permutation operations from `fingroup` and avoids a
dependency on the larger `solvable` library.

## Proof structure

1. `sign_test_ok` connects a finite transposition test to MathComp's
   sign. `table_check` enumerates all 5^5 image lists and checks the
   selected rows on all five inputs by VM reduction. `table_ok` proves
   that every even permutation is covered. A missing row would use
   (0,0) and fail the slope check on state 0.
2. `shift` proves the shift law by induction. `block` combines it
   with the checked endpoint and slope 3^34 for each of the 300 traces.
3. `inverse_eq` uses the standard library's extended Euclidean algorithm.
   `blocks_ok` proves the modulus formula and the simulation for every
   nonnegative lift of the packed residue, with a common even final
   anchor for all five starting states.
4. `choose_y` constructs two representatives in [9N/2, 9N) separated
   by the packed modulus 2N. At least one is a unit modulo 3.
   `prefix_exists` recovers the corresponding quotient and row.
   `prefix_returns` proves that the first-fit search succeeds and
   reaches a valid input to the blocks. The zero fallback in the
   total Rocq function is unreachable. The empty list gives 48.
5. The final theorem instantiates the simulation at state 0.
   The proof concerns the Rocq implementation of the given algorithm.
   It does not formalize Python semantics or Barrington's theorem.
