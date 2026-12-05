import RemainderTables.Modular
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.BigOperators.Intervals
import RemainderTables.Matrix
import RemainderTables.Nonzero
import RemainderTables.Moebius

open Finset

namespace RemainderTables

/-- Every consecutive square remainder table of size at least two, starting
at an integer at least two, has nonzero integer determinant. -/
theorem determinant_ne_zero {a N : ℕ} (ha : 2 ≤ a) (h : a < N) :
    (remainder a N).det ≠ 0 := by
  have ha' : 0 < a := by omega
  have hb := bracket_ne_zero ha h (coords a N) (coords_divisors ha')
  have hp : (∏ j : Index a N, -(j.val : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have := (Finset.mem_Icc.mp j.property).1
    exact neg_ne_zero.mpr (by exact_mod_cast (by omega : j.val ≠ 0))
  intro hz
  exact (mul_ne_zero hp hb) ((determinant_coords (N := N) ha').symm.trans (by simp [hz]))

/-- The remainder table admits a two-sided inverse over the rationals. -/
theorem invertible_over_rat {a N : ℕ} (ha : 2 ≤ a) (h : a < N) :
    IsUnit ((Int.castRingHom ℚ).mapMatrix (remainder a N)) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  change ((remainder a N).det : ℚ) ≠ 0
  exact_mod_cast determinant_ne_zero ha h

/-- Closed determinant formula on an arbitrary interval, including a singleton.
The signed product equals (-1)^(N-a+1) times N!/(a-1)!. -/
theorem determinant_formula {a N : ℕ} (ha : 2 ≤ a) (h : a ≤ N) :
    ((remainder a N).det : ℚ) = (∏ j : Index a N, -(j.val : ℚ)) *
      ((∑ d ∈ Icc 1 (a - 1), weightedMoebius (N / d) / d) -
        ((a : ℚ) - 1) / a * weightedMoebius (N / a)) := by
  rw [determinant_coords (by omega : 0 < a)]
  congr 1
  apply interval_moebius ha h
  intro i
  have hc := congrArg (fun z : ℤ => (z : ℚ)) (coords_divisors (by omega : 0 < a) i)
  simpa only [Int.cast_sum, apply_ite, Int.cast_zero, Int.cast_natCast, Int.cast_one] using hc

/-- A prime in the upper half of the interval of positive integers up to N,
strictly greater than a, cannot divide the determinant. -/
theorem prime_not_dvd_det {a N p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hpa : a < p) (hpN : p ≤ N) (hNp : N < 2 * p) :
    ¬(p : ℤ) ∣ (remainder a N).det :=
  prime_not_dvd_of_determinant_coords ha hp hpa hpN hNp (coords a N)
    (coords_divisors (by omega)) _ (determinant_coords (by omega))

private theorem signed_product {a N : ℕ} (ha : 0 < a) (h : a ≤ N) :
    (∏ j : Index a N, -(j.val : ℚ)) =
      (-1 : ℚ) ^ (N + 1 - a) * ((N.factorial : ℚ) / (a - 1).factorial) := by
  trans ∏ j ∈ Icc a N, -(j : ℚ)
  · exact Finset.prod_attach (Icc a N) (fun j => -(j : ℚ))
  rw [Finset.prod_neg, Nat.card_Icc]
  congr 1
  apply (eq_div_iff (by positivity)).mpr
  have hp := Finset.prod_Ico_consecutive (fun k => k) (show 1 ≤ a by omega) (show a ≤ N + 1 by omega)
  have ha' := Finset.prod_Ico_id_eq_factorial (a - 1)
  rw [show a - 1 + 1 = a by omega] at ha'
  rw [ha', Finset.prod_Ico_id_eq_factorial, Finset.Ico_add_one_right_eq_Icc] at hp
  rw [mul_comm] at hp
  simpa using congrArg (Nat.castRingHom ℚ) hp

/-- For rows and moduli 2 through N the bracket has just two Möbius sums. -/
theorem determinant_two {N : ℕ} (h : 2 ≤ N) :
    ((remainder 2 N).det : ℚ) = (-1 : ℚ) ^ (N - 1) * N.factorial *
      (weightedMoebius N - weightedMoebius (N / 2) / 2) := by
  rw [determinant_formula (by decide : 2 ≤ 2) h, signed_product (by decide) h]
  norm_num [show N + 1 - 2 = N - 1 by omega, div_eq_mul_inv, mul_comm]

end RemainderTables
