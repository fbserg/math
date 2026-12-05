import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

open Matrix Finset
open scoped BigOperators

namespace RemainderTables

abbrev Index (a N : ℕ) := ↥(Icc a N)

/-- Rows and moduli run over the same inclusive interval. -/
def remainder (a N : ℕ) : Matrix (Index a N) (Index a N) ℤ :=
  fun i j => ((i.val % j.val : ℕ) : ℤ)

private def floors (a N : ℕ) : Matrix (Index a N) (Index a N) ℤ :=
  fun i j => ((i.val / j.val : ℕ) : ℤ)

private theorem floors_det {a N : ℕ} (ha : 0 < a) : (floors a N).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    have hi := (Finset.mem_Icc.mp i.property).1
    simp [floors, Nat.div_self (by omega : 0 < i.val)]
  · intro i j hij
    simp [floors, Nat.div_eq_of_lt (show i.val < j.val from hij)]

/-- Integer coordinates of the row labels in the basis of floor columns. -/
noncomputable def coords (a N : ℕ) : Index a N → ℤ :=
  Matrix.cramer (floors a N) (fun i => (i.val : ℤ))

private theorem floors_coords {a N : ℕ} (ha : 0 < a) (i : Index a N) :
    ∑ j : Index a N, ((i.val / j.val : ℕ) : ℤ) * coords a N j = i.val := by
  have h := Matrix.mulVec_cramer (floors a N) (fun i => (i.val : ℤ))
  rw [floors_det ha, one_smul] at h
  exact congrFun h i

/-- Consecutive rows of the floor matrix differ precisely at divisors. -/
theorem coords_divisors {a N : ℕ} (ha : 0 < a) (i : Index a N) :
    (∑ j : Index a N, if j.val ∣ i.val then coords a N j else 0) =
    (if i.val = a then (a : ℤ) else 1) := by
  obtain ⟨hi, hiN⟩ := Finset.mem_Icc.mp i.property
  by_cases h : i.val = a
  · rw [if_pos h]
    trans (i.val : ℤ)
    swap
    · exact_mod_cast h
    rw [← floors_coords ha i]
    apply Finset.sum_congr rfl
    intro j _
    have hj := (Finset.mem_Icc.mp j.property).1
    by_cases he : j.val = i.val
    · simp [he, Nat.div_self (by omega : 0 < i.val)]
    · have hlt : i.val < j.val := by omega
      have hnd : ¬j.val ∣ i.val := fun hd => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hd)
      simp [hnd, Nat.div_eq_of_lt hlt]
  · rw [if_neg h]
    let k : Index a N := ⟨i.val - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hki : k.val + 1 = i.val := by dsimp [k]; omega
    have hd : ∀ j : Index a N,
        (if j.val ∣ i.val then coords a N j else 0) =
        ((i.val / j.val : ℕ) : ℤ) * coords a N j -
        ((k.val / j.val : ℕ) : ℤ) * coords a N j := by
      intro j
      rw [← hki]
      split_ifs with hj
      · rw [Nat.succ_div_of_dvd hj, Nat.cast_add, Nat.cast_one]; ring
      · rw [Nat.succ_div_of_not_dvd hj]; ring
    simp_rw [hd]
    rw [Finset.sum_sub_distrib, floors_coords ha, floors_coords ha]
    omega

/-- The determinant is a product times one rational sum. -/
theorem determinant_coords {a N : ℕ} (ha : 0 < a) :
    ((remainder a N).det : ℚ) =
    (∏ j : Index a N, -(j.val : ℚ)) *
      (1 - ∑ i : Index a N, (coords a N i : ℚ) / (i.val : ℚ)) := by
  let F := (Int.castRingHom ℚ).mapMatrix (floors a N)
  let u := fun i : Index a N => (coords a N i : ℚ)
  let v := fun j : Index a N => -(1 / (j.val : ℚ))
  let d := fun j : Index a N => -(j.val : ℚ)
  have hf : F.det = 1 := by
    dsimp only [F]
    rw [← RingHom.map_det, floors_det ha, map_one]
  have hsum (i : Index a N) : ∑ j, F i j * u j = (i.val : ℚ) := by
    change ∑ j : Index a N, (((i.val / j.val : ℕ) : ℤ) : ℚ) * (coords a N j : ℚ) = _
    exact_mod_cast floors_coords ha i
  have heq : (Int.castRingHom ℚ).mapMatrix (remainder a N) =
      F * (1 + replicateCol Unit u * replicateRow Unit v) * diagonal d := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_diagonal]
    change (((i.val % j.val : ℕ) : ℤ) : ℚ) =
      (F i j + ((F * replicateCol Unit u) * replicateRow Unit v) i j) * d j
    simp only [Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply, replicateRow_apply]
    rw [hsum i]
    change _ = ((((i.val / j.val : ℕ) : ℤ) : ℚ) + (i.val : ℚ) * -(1 / (j.val : ℚ))) * -(j.val : ℚ)
    have hj : (j.val : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp j.property).1
      exact_mod_cast (by omega : j.val ≠ 0)
    have hm := Nat.mod_add_div i.val j.val
    have hm' : ((i.val % j.val : ℕ) : ℚ) + j.val * ((i.val / j.val : ℕ) : ℚ) = i.val := by
      exact_mod_cast hm
    simp only [Int.cast_natCast]
    field_simp
    linear_combination (j.val : ℚ) * hm'
  change (Int.castRingHom ℚ) (remainder a N).det = _
  rw [RingHom.map_det, heq, det_mul, det_mul, hf, one_mul,
      det_one_add_replicateCol_mul_replicateRow, det_diagonal, mul_comm]
  congr 1
  simp [dotProduct, v, u, div_eq_mul_inv, mul_comm, sub_eq_add_neg]

/-- Integer row reduction turns the table into a diagonal matrix plus a matrix
whose columns all equal the vector of floor coordinates. -/
theorem kernel_equations {K : Type*} [Field K] {a N : ℕ} (ha : 0 < a)
    (x : Index a N → K) :
    (Int.castRingHom K).mapMatrix (remainder a N) *ᵥ x = 0 ↔
      ∀ i, (coords a N i : K) * (∑ j, x j) = (i.val : K) * x i := by
  let F := (Int.castRingHom K).mapMatrix (floors a N)
  let C : Matrix (Index a N) (Index a N) K := fun i _ => (coords a N i : K)
  let D := diagonal (fun j : Index a N => (j.val : K))
  have hf : F.det ≠ 0 := by
    dsimp only [F]
    rw [← RingHom.map_det, floors_det ha, map_one]
    exact one_ne_zero
  have factored : (Int.castRingHom K).mapMatrix (remainder a N) = F * (C - D) := by
    rw [mul_sub]
    ext i j
    have hc := congrArg (Int.castRingHom K) (floors_coords ha i)
    have hm := congrArg (Nat.castRingHom K) (Nat.mod_add_div i.val j.val)
    change (((i.val % j.val : ℕ) : ℤ) : K) = (F * C) i j - (F * D) i j
    rw [Int.cast_natCast]
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hs : ∑ k, F i k * C k j = (i.val : K) := by
      simpa [F, C, floors] using hc
    rw [hs]
    change _ = (i.val : K) - (((i.val / j.val : ℕ) : ℤ) : K) * (j.val : K)
    rw [Int.cast_natCast]
    apply eq_sub_of_add_eq
    simpa [mul_comm] using hm
  rw [factored, ← Matrix.mulVec_mulVec]
  constructor
  · intro h i
    have ht := Matrix.eq_zero_of_mulVec_eq_zero hf h
    rw [Matrix.sub_mulVec] at ht
    have hi := congrFun (sub_eq_zero.mp ht) i
    simpa [C, D, Matrix.mulVec, dotProduct, ← Finset.mul_sum, Matrix.diagonal_apply,
      ite_mul] using hi
  · intro h
    have ht : (C - D) *ᵥ x = 0 := by
      rw [Matrix.sub_mulVec, sub_eq_zero]
      funext i
      simpa [C, D, Matrix.mulVec, dotProduct, ← Finset.mul_sum, Matrix.diagonal_apply,
        ite_mul] using h i
    rw [ht, Matrix.mulVec_zero]

end RemainderTables
