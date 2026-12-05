import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace RemainderTables

private theorem dvd_eq_of_lt_twice {j i : ℕ} (hi : i < 2 * j)
    (hd : j ∣ i) (hip : 0 < i) : i = j := by
  obtain ⟨k, hk⟩ := hd
  have hkp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp_all
  have hkn : k < 2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left j h
    omega
  have : k = 1 := by omega
  simp_all

/-- A prime in the interval with no second multiple there cannot divide the determinant. -/
theorem prime_not_dvd_of_determinant_coords {a N p : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hpa : a < p) (hpN : p ≤ N) (hNp : N < 2 * p)
    (c : (↥(Finset.Icc a N)) → ℤ)
    (hc : ∀ i : ↥(Finset.Icc a N), (∑ j : ↥(Finset.Icc a N), if (j.val ∣ i.val) then c j else 0) =
      (if i.val = a then (a : ℤ) else 1))
    (z : ℤ) (hz : (z : ℚ) = (∏ i : ↥(Finset.Icc a N), -(i.val : ℚ)) *
      (1 - ∑ i : ↥(Finset.Icc a N), (c i : ℚ) / (i.val : ℚ))) :
    ¬(p : ℤ) ∣ z := by
  classical
  let I := ↥(Finset.Icc a N)
  have hlo (i : I) : a ≤ i.val := (Finset.mem_Icc.mp i.property).1
  have hhi (i : I) : i.val ≤ N := (Finset.mem_Icc.mp i.property).2
  have hpos (i : I) : 0 < i.val := by have := hlo i; omega
  have hden (i : I) : (i.val : ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  let ip : I := ⟨p, Finset.mem_Icc.mpr ⟨hpa.le, hpN⟩⟩
  have hcp : c ip = 1 := by
    have hsum := hc ip
    have hne : ip.val ≠ a := hpa.ne'
    rw [if_neg hne, Finset.sum_eq_single ip] at hsum
    · simpa using hsum
    · intro j _ hne
      rw [if_neg]
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · have := hlo j
        omega
      · exact hne (Subtype.ext h)
    · intro h
      exact (h (Finset.mem_attach _ _)).elim
  have hpnot (i : I) (hi : i ≠ ip) : ¬p ∣ i.val := by
    intro hd
    apply hi
    apply Subtype.ext
    apply dvd_eq_of_lt_twice _ hd (hpos i)
    have := hhi i
    omega
  let P : ℤ := ∏ j : I, -(j.val : ℤ)
  let P' (i : I) : ℤ := ∏ j ∈ Finset.univ.erase i, -(j.val : ℤ)
  have hprod (i : I) : P' i * -(i.val : ℤ) = P := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have heqi : z = P + ∑ i : I, P' i * c i := by
    have hterm (i : I) : (P' i : ℚ) * (c i : ℚ) = -((P : ℚ) * ((c i : ℚ) / (i.val : ℚ))) := by
      have hq : (P' i : ℚ) * -(i.val : ℚ) = (P : ℚ) := by exact_mod_cast hprod i
      rw [← hq]
      field_simp [hden i] <;> ring
    have hs : (z : ℚ) = (P : ℚ) + ∑ i : I, (P' i : ℚ) * (c i : ℚ) := by
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hz, show (P : ℚ) = ∏ i : I, -(i.val : ℚ) by simp [P]]
      ring
    exact_mod_cast hs
  letI : Fact p.Prime := ⟨hp⟩
  have hcast (i : I) : ((P' i : ℤ) : ZMod p) =
      ∏ j ∈ Finset.univ.erase i, -(j.val : ZMod p) := by simp [P']
  have hpzero : (ip.val : ZMod p) = 0 := by simp [ip]
  have hPzero : (P : ZMod p) = 0 := by
    rw [← hprod ip, Int.cast_mul, Int.cast_neg, Int.cast_natCast, hpzero, neg_zero, mul_zero]
  intro hd
  have hzz : (z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hzs : (∑ i : I, (P' i : ZMod p) * (c i : ZMod p)) = 0 := by
    simpa [hPzero, hzz] using (congrArg (fun k : ℤ => (k : ZMod p)) heqi).symm
  rw [Finset.sum_eq_single ip] at hzs
  · rw [hcp, Int.cast_one, mul_one, hcast] at hzs
    exact (Finset.prod_ne_zero_iff.mpr (fun j hj => neg_ne_zero.mpr
      ((CharP.cast_eq_zero_iff (ZMod p) p j.val).not.mpr (hpnot j (Finset.mem_erase.mp hj).1)))) hzs
  · intro i _ hi
    rw [hcast, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ ip⟩)
      (by rw [hpzero, neg_zero]), zero_mul]
  · simp

/-- The factor in the determinant that remains after removing the diagonal product. -/
theorem bracket_ne_zero {a N : ℕ} (ha : 2 ≤ a) (hlt : a < N)
    (c : (↥(Finset.Icc a N)) → ℤ)
    (hc : ∀ i : ↥(Finset.Icc a N), (∑ j : ↥(Finset.Icc a N), if (j.val ∣ i.val) then c j else 0) =
      (if i.val = a then (a : ℤ) else 1)) :
    (1 : ℚ) - (∑ i : ↥(Finset.Icc a N), (c i : ℚ) / (i.val : ℚ)) ≠ 0 := by
  classical
  let I := ↥(Finset.Icc a N)
  have hlo (i : I) : a ≤ i.val := (Finset.mem_Icc.mp i.property).1
  have hhi (i : I) : i.val ≤ N := (Finset.mem_Icc.mp i.property).2
  have hpos (i : I) : 0 < i.val := by have := hlo i; omega
  have hden (i : I) : (i.val : ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  let ia : I := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩⟩
  by_cases hsmall : N < 2 * a
  · let ib : I := ⟨N, Finset.mem_Icc.mpr ⟨hlt.le, le_rfl⟩⟩
    have hnot : ib ≠ ia := fun h => hlt.ne (congrArg Subtype.val h).symm
    have hc' (i : I) : c i = if i.val = a then (a : ℤ) else 1 := by
      rw [← hc i, Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        rw [if_neg]
        intro hd
        apply hne
        apply Subtype.ext
        symm
        apply dvd_eq_of_lt_twice _ hd (hpos i)
        have := hhi i
        have := hlo j
        omega
      · intro h
        exact (h (Finset.mem_attach _ _)).elim
    have hai : (c ia : ℚ) / (ia.val : ℚ) = 1 := by
      rw [hc', if_pos rfl, Int.cast_natCast]
      exact div_self (hden ia)
    have hnonneg (i : I) : 0 ≤ (c i : ℚ) / (i.val : ℚ) := by
      apply div_nonneg _ (by positivity)
      rw [hc']
      split <;> positivity
    have hbi : 0 < (c ib : ℚ) / (ib.val : ℚ) := by
      rw [hc', if_neg hlt.ne']
      exact div_pos (by norm_num) (by exact_mod_cast hpos ib)
    have htail : 0 < ∑ i ∈ Finset.univ.erase ia, (c i : ℚ) / (i.val : ℚ) :=
      lt_of_lt_of_le hbi (Finset.single_le_sum (fun i _ => hnonneg i)
        (Finset.mem_erase.mpr ⟨hnot, Finset.mem_univ _⟩))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ia), hai]
    exact ne_of_lt (by linarith)
  · obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
    intro hb
    exact (prime_not_dvd_of_determinant_coords ha hp (by omega) (by omega) (by omega)
      c hc 0 (by rw [hb, mul_zero, Int.cast_zero])) (dvd_zero _)

end RemainderTables
