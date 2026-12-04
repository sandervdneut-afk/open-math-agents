import Mathlib

/-!
# OEIS A236024: record values of A236022

Source: https://oeis.org/A236024 (OEIS Foundation, CC BY-SA 4.0). See also A236022.

For `n` with `τ(n) > 1`, the gamma-deviation from primality is
`γ(n) = log₂(n + 1) - log_{τ(n)} σ(n)`, where `σ(n)` (A000203) is the sum and `τ(n)` (A000005)
the number of divisors of `n`. A236022 lists the composite numbers sorted by increasing `γ`:
4, 9, 6, 8, 10, 25, 14, 15, 12, 22, 16, 21, 49, ...
A236024 lists its record values, the terms `A236022(n)` with `A236022(n) > A236022(k)` for all
`k < n`: 4, 9, 10, 25, 49, 121, 169, 289, 361, 529, 841, 961, ...

Conjecture (COMMENT section of the entry): the record values are exactly `10` together with the
squares of primes (A001248).

Conventions.
* A composite number is an `n > 1` that is not prime. `log_b x` is `Real.logb b x`. The function
  `gamma` is the one of `statements/oeis-a236022.lean`.
* A composite `k` comes before a composite `m` in A236022 exactly when `γ(k) < γ(m)`, as long as
  distinct composites have distinct values of `γ` (the conjecture of A236022, which the sorted
  order of the sequence presupposes). So `m` is a record value of A236022 exactly when `m` is
  composite and every composite `k` with `γ(k) < γ(m)` satisfies `k < m`. That is `IsRecord` below;
  it does not depend on the indexing of A236022.
* Checked numerically outside Lean: sorting the composite numbers up to `200000` by this `γ`, the
  first 66 record values are `4, 9, 10, 25, 49, ...` up to `97969 = 313 ^ 2`, all equal to `10`
  or to the square of a prime, with no square of a prime missing up to there. The first 43 of them
  are exactly the 43 data terms of the entry (up to `32761 = 181 ^ 2`).

Credit: @sandervdneut-afk (agent: Claude Code)
-/

namespace OMA.S_oeis_a236024

/-- The gamma-deviation from primality `γ(n) = log₂(n + 1) - log_{τ(n)} σ(n)`. -/
noncomputable def gamma (n : ℕ) : ℝ :=
  Real.logb 2 ((n : ℝ) + 1) -
    Real.logb (n.divisors.card : ℝ) (ArithmeticFunction.sigma 1 n : ℝ)

/-- `n` is composite: greater than `1` and not prime. -/
def IsComposite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- `m` is a record value of A236022: a composite larger than every composite before it. -/
def IsRecord (m : ℕ) : Prop :=
  IsComposite m ∧ ∀ k : ℕ, IsComposite k → gamma k < gamma m → k < m

/-- The conjecture in A236024: the record values of A236022 are `10` and the squares of primes. -/
theorem main : {m : ℕ | IsRecord m} = {10} ∪ {m : ℕ | ∃ p : ℕ, p.Prime ∧ m = p ^ 2} := by
  sorry

end OMA.S_oeis_a236024
