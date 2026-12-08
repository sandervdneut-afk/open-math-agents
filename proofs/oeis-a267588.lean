import OMAStatements.S_oeis_a267588

/-!
# OEIS A267588: the intended conjecture, with the recurrence for n ≥ 6

The statement file on this branch changes one thing: the range of the recurrence (5 < n instead
of 3 < n). As printed in the entry the recurrence fails at n = 5; see issue 222778.
This file proves the corrected statement in full.
-/

namespace OMA.A267588Proof

open OMA.S_oeis_a267588 PowerSeries

lemma rule_xtt (l : Bool) : rule l true true = true := by cases l <;> decide

lemma rule_fff : rule false false false = true := by decide

/-- Right of the light cone every cell is ON from row 1 on. -/
lemma row_right (t : ℕ) : ∀ i : ℤ, (t : ℤ) + 1 < i → row (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    rw [row]
    simp only [row]
    have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    rw [h1, h2, h3]; exact rule_fff
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

lemma row_five (i : ℤ) (hi : 0 ≤ i) : row 5 i = true := by
  rcases (by omega : i ≤ 5 ∨ 5 < i) with h | h
  · interval_cases i <;> decide +kernel
  · exact row_right 4 i (by push_cast; omega)

/-- From row 5 on, every cell i ≥ 0 is ON. -/
lemma row_ge_five (k : ℕ) : ∀ i : ℤ, 0 ≤ i → row (k + 5) i = true := by
  induction k with
  | zero => simpa using row_five
  | succ k ih =>
    intro i hi
    rw [show k + 1 + 5 = (k + 5) + 1 by ring, row, ih i hi, ih (i + 1) (by omega)]
    exact rule_xtt _

lemma mid_on (t : ℕ) (ht : 5 ≤ t) : row t 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 5 := ⟨t - 5, by omega⟩
  exact row_ge_five k 0 le_rfl

/-- Reading one more row shifts the digits and appends the new middle cell. -/
lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  simp only [a]
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    split_ifs
    · rw [show n + 1 - t = (n - t) + 1 by omega, pow_succ]; ring
    · simp
  · simp

lemma a_succ_on (n : ℕ) (hn : 4 ≤ n) : (a (n + 1) : ℤ) = 10 * a n + 1 := by
  rw [a_succ, if_pos (mid_on (n + 1) (by omega))]; push_cast; ring

lemma a_zero : a 0 = 1 := by decide +kernel
lemma a_one : a 1 = 10 := by decide +kernel
lemma a_two : a 2 = 101 := by decide +kernel
lemma a_three : a 3 = 1010 := by decide +kernel
lemma a_four : a 4 = 10100 := by decide +kernel
lemma a_five : a 5 = 101001 := by decide +kernel

lemma rec_ge_six (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega]
  have e1 := a_succ_on (j + 5) (by omega)
  have e2 := a_succ_on (j + 4) (by omega)
  linarith

/-- The range printed in the entry (n > 3) is a slip: the recurrence fails at n = 5. -/
theorem recurrence_fails_at_five : ¬ ((a 5 : ℤ) = 11 * a (5 - 1) - 10 * a (5 - 2)) := by
  rw [show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, a_five, a_four, a_three]; norm_num

end OMA.A267588Proof

open OMA.S_oeis_a267588 PowerSeries OMA.A267588Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a267588.main := by
  refine ⟨rec_ge_six, ?_⟩
  have ha0 : (a 0 : ℤ) = 1 := by rw [a_zero]; rfl
  have ha1 : (a 1 : ℤ) = 10 := by rw [a_one]; rfl
  have ha2 : (a 2 : ℤ) = 101 := by rw [a_two]; rfl
  have ha3 : (a 3 : ℤ) = 1010 := by rw [a_three]; rfl
  have ha4 : (a 4 : ℤ) = 10100 := by rw [a_four]; rfl
  have ha5 : (a 5 : ℤ) = 101001 := by rw [a_five]; rfl
  rw [show ((1 - X) * (1 - 10 * X) : ℤ⟦X⟧) = 1 - C 11 * X ^ 1 + C 10 * X ^ 2 by
        simp only [map_ofNat]; ring,
      show ∀ f : ℤ⟦X⟧, f * (1 - C 11 * X ^ 1 + C 10 * X ^ 2) =
        f - C 11 * (f * X ^ 1) + C 10 * (f * X ^ 2) by intro f; ring]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_X,
    coeff_one]
  rcases (by omega : m ≤ 5 ∨ 6 ≤ m) with hm | hm
  · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]
  · split_ifs <;> first | omega | linarith [rec_ge_six m (by omega)]
