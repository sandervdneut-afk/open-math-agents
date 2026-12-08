import OMAStatements.S_oeis_a267882

/-!
# OEIS A267882: the intended conjecture, with the recurrence for n ≥ 6

The statement file on this branch changes one thing: the range of the recurrence (5 < n instead
of 2 < n). As printed in the entry the recurrence fails at n = 5; see issue 222798.
This file proves the corrected statement in full.
-/

namespace OMA.A267882Proof

open OMA.S_oeis_a267882 PowerSeries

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
    rw [h1, h2, h3]; decide
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

/-- Left of the light cone every cell is ON from row 1 on. -/
lemma row_left (t : ℕ) : ∀ i : ℤ, i < -((t : ℤ) + 1) → row (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    rw [row]
    simp only [row]
    have h1 : decide (i - 1 = 0) = false := by simp; omega
    have h2 : decide (i = 0) = false := by simp; omega
    have h3 : decide (i + 1 = 0) = false := by simp; omega
    rw [h1, h2, h3]; decide
  | succ t ih =>
    intro i hi
    push_cast at hi
    rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

lemma row_four (i : ℤ) : row 4 i = true := by
  rcases (by omega : i < -4 ∨ (-4 ≤ i ∧ i ≤ 4) ∨ 4 < i) with h | ⟨h1, h2⟩ | h
  · exact row_left 3 i (by norm_num; omega)
  · interval_cases i <;> decide +kernel
  · exact row_right 3 i (by norm_num; omega)

/-- From row 4 on, every cell is ON. -/
lemma row_ge_four (k : ℕ) : ∀ i : ℤ, row (k + 4) i = true := by
  induction k with
  | zero => simpa using row_four
  | succ k ih =>
    intro i
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, row, ih, ih, ih]
    decide

lemma on_ge_four (t : ℕ) (ht : 4 ≤ t) : on t = 2 * t + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
  simp [on, row_ge_four]

lemma a_succ (n : ℕ) : a (n + 1) = a n + on (n + 1) := by
  simp only [a]
  rw [Finset.sum_range_succ]

lemma a_three : a 3 = 10 := by decide +kernel

/-- Closed form: a(n) + 5 = n^2 + 2n for n ≥ 3. -/
lemma a_closed (n : ℕ) (hn : 3 ≤ n) : a n + 5 = n ^ 2 + 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => rw [a_three]; norm_num
  | succ n hn ih =>
    rw [a_succ, on_ge_four (n + 1) (by omega)]
    nlinarith [ih]

lemma a_closed_int (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = (n : ℤ) ^ 2 + 2 * n - 5 := by
  have h := a_closed n hn
  have h' : ((a n + 5 : ℕ) : ℤ) = ((n ^ 2 + 2 * n : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith

lemma a_zero : a 0 = 1 := by decide +kernel
lemma a_one : a 1 = 1 := by decide +kernel
lemma a_two : a 2 = 4 := by decide +kernel
lemma a_four : a 4 = 19 := by have := a_closed 4 (by norm_num); omega
lemma a_five : a 5 = 30 := by have := a_closed 5 (by norm_num); omega

lemma rec_ge_six (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega,
    show j + 6 - 3 = j + 3 by omega, a_closed_int (j + 6) (by omega),
    a_closed_int (j + 5) (by omega), a_closed_int (j + 4) (by omega),
    a_closed_int (j + 3) (by omega)]
  push_cast
  ring

/-- The range printed in the entry (n > 2) is a slip: the recurrence fails at n = 5. -/
theorem recurrence_fails_at_five :
    ¬ ((a 5 : ℤ) = 3 * a (5 - 1) - 3 * a (5 - 2) + a (5 - 3)) := by
  rw [show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, a_five, a_four,
    a_three, a_two]
  norm_num

end OMA.A267882Proof

open OMA.S_oeis_a267882 PowerSeries OMA.A267882Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a267882.main := by
  have ha0 : (a 0 : ℤ) = 1 := by rw [a_zero]; rfl
  have ha1 : (a 1 : ℤ) = 1 := by rw [a_one]; rfl
  have ha2 : (a 2 : ℤ) = 4 := by rw [a_two]; rfl
  have ha3 : (a 3 : ℤ) = 10 := by rw [a_three]; rfl
  have ha4 : (a 4 : ℤ) = 19 := by rw [a_four]; rfl
  have ha5 : (a 5 : ℤ) = 30 := by rw [a_five]; rfl
  refine ⟨rec_ge_six, ?_, ?_⟩
  · rw [show ((1 - X) ^ 3 : ℤ⟦X⟧) = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 by
          simp only [map_ofNat]; ring,
        show ∀ f : ℤ⟦X⟧, f * (1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3) =
          f - C 3 * (f * X ^ 1) + C 3 * (f * X ^ 2) - f * X ^ 3 by intro f; ring,
        show (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + C 4 * X ^ 2 - X ^ 5 by
          simp only [map_ofNat]; ring]
    ext m
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C,
      coeff_X_pow]
    rcases (by omega : m ≤ 5 ∨ 6 ≤ m) with hm | hm
    · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]
    · split_ifs <;> first | omega | linarith [rec_ge_six m (by omega)]
  · rw [show (PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 : ℚ⟦X⟧) =
          exp ℚ * X ^ 2 + C 3 * (exp ℚ * X ^ 1) - C 5 * exp ℚ + C (1 / 2 : ℚ) * X ^ 2
            + C 3 * X ^ 1 + C 6 by
          simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases (by omega : n ≤ 2 ∨ 3 ≤ n) with hn | hn
    · have q0 : (a 0 : ℚ) = 1 := by rw [a_zero]; rfl
      have q1 : (a 1 : ℚ) = 1 := by rw [a_one]; rfl
      have q2 : (a 2 : ℚ) = 4 := by rw [a_two]; rfl
      interval_cases n <;> simp [q0, q1, q2, Nat.factorial] <;> norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      have hq : (a (j + 3) : ℚ) = ((j : ℚ) + 3) ^ 2 + 2 * ((j : ℚ) + 3) - 5 := by
        have h := a_closed_int (j + 3) (by omega)
        have h' : ((a (j + 3) : ℤ) : ℚ) = (((j + 3 : ℕ) : ℤ) ^ 2 + 2 * ((j + 3 : ℕ) : ℤ) - 5 : ℤ) := by
          rw [h]
        push_cast at h'
        linarith
      have f2 : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
      have f3 : (j + 3).factorial = (j + 3) * ((j + 2) * (j + 1).factorial) := by
        rw [← f2]; exact Nat.factorial_succ (j + 2)
      rw [if_pos (show 2 ≤ j + 3 by omega), if_pos (show 1 ≤ j + 3 by omega),
        if_neg (show ¬ (j + 3 - 2 = 0) by omega), if_neg (show ¬ (j + 3 - 1 = 0) by omega),
        if_neg (show ¬ (j + 3 = 0) by omega), show j + 3 - 2 = j + 1 by omega,
        show j + 3 - 1 = j + 2 by omega, f2, f3, hq]
      have hf : ((j + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j + 1)
      push_cast
      field_simp
      ring
