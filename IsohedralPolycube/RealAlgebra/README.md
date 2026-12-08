# Signed remainder sequences

The Sturm–Tarski proof uses Tau Ceti's Apache-2.0 development of signs, jumps and signed remainder sequences. `EuclideanSequence.lean` uses Mathlib's development of the Sturm sequence. The sources carry their upstream copyright and author notices. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/ebf906d86e5a6c030784e2bb5953412b0f166b8d/TauCeti/Algebra/Polynomial/Sturm) · [Mathlib](https://github.com/leanprover-community/mathlib4/blob/516d31250e96c4e8e76888c3d8e2e43a9642b9ee/Mathlib/Algebra/Polynomial/Sturm/Sequence.lean) · [Apache-2.0 license](../../LICENSE)

`IntervalSigns.lean` derives the interval-sign property from the intermediate value theorem for real polynomials. `SturmQuery.lean` uses the resulting count to test a Boolean combination of signs at the distinct real roots of a polynomial.
