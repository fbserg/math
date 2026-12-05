import RemainderTables.Count
import RemainderTables.Matrix
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
namespace RemainderTables

/-- If a proper row label is divisible by p, at least one p-divisible floor
coordinate is nonzero modulo p. -/
theorem exists_coords_ne_zero_mod {a N p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hex : ∃ i, a < i ∧ i ≤ N ∧ p ∣ i) :
    ∃ i : Index a N, p ∣ i.val ∧ (coords a N i : ZMod p) ≠ 0 := by
  classical
  let m := (a / p + 1) * p
  have hmp : p ∣ m := dvd_mul_left _ _
  have hm0 : a < m := by
    dsimp [m]
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  have hmN : m ≤ N := by
    obtain ⟨i, hai, hiN, k, hk⟩ := hex
    have hk' : a / p < k := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      rwa [mul_comm, ← hk]
    exact (calc
      m ≤ k * p := Nat.mul_le_mul_right _ hk'
      _ = i := by rw [mul_comm, ← hk]
      _ ≤ N := hiN)
  let i : Index a N := ⟨m, Finset.mem_Icc.mpr ⟨hm0.le, hmN⟩⟩
  let ia : Index a N := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hm0.le.trans hmN⟩⟩
  have hc := coords_divisors (by omega : 0 < a) i
  rw [if_neg hm0.ne'] at hc
  have hj (j : Index a N) : j.val ∣ m → j = i ∨ (j = ia ∧ p = a) := by
    intro hd
    by_cases hp' : a < p
    · have hm : m = p := by simp [m, Nat.div_eq_of_lt hp']
      rw [hm] at hd
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · have hl := (Finset.mem_Icc.mp j.property).1
        omega
      · exact Or.inl (Subtype.ext (h.trans hm.symm))
    · have hm' : m ≤ a + p := by
        simp only [m, Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, mul_zero] at hk
        omega
      by_cases hk1 : k = 1
      · exact Or.inl (Subtype.ext (by simpa only [hk1, Nat.mul_one] using hk.symm))
      · have h : 2 * j.val ≤ m := by
          rw [hk, mul_comm 2]
          exact Nat.mul_le_mul_left _ (by omega)
        have hja : a ≤ j.val := (Finset.mem_Icc.mp j.property).1
        exact Or.inr ⟨Subtype.ext (by change j.val = a; omega), by omega⟩
  have hca : coords a N ia = a := by
    have h := coords_divisors (by omega : 0 < a) ia
    rw [if_pos rfl, Finset.sum_eq_single ia] at h
    · simpa using h
    · intro j _ hj
      rw [if_neg]
      intro hd
      apply hj
      apply Subtype.ext
      have hja := (Finset.mem_Icc.mp j.property).1
      have hd' : j.val ≤ a := Nat.le_of_dvd (by omega) hd
      show j.val = a
      omega
    · simp
  have hisum : ∑ j : Index a N, (if j.val ∣ m then (coords a N j : ZMod p) else 0) = 1 := by
    have hc' := congrArg (fun x : ℤ => (x : ZMod p)) hc
    simpa only [Int.cast_sum, apply_ite, Int.cast_zero, Int.cast_one] using hc'
  rw [Finset.sum_eq_single i] at hisum
  · have hi : (coords a N i : ZMod p) = 1 := by simpa only [if_pos (show i.val ∣ m from dvd_refl m)] using hisum
    letI : Fact p.Prime := ⟨hp⟩
    exact ⟨i, hmp, hi.symm ▸ one_ne_zero⟩
  · intro j _ hji
    split_ifs with hd
    swap
    · rfl
    rcases hj j hd with h | ⟨h, hpa⟩
    · exact (hji h).elim
    · rw [h, hca, Int.cast_natCast, ← hpa]
      simp
  · simp

open Matrix Finset

/-- All column relations modulo p come from the equal columns at multiples
of p, provided at least one multiple lies strictly above the first label. -/
theorem modular_kernel_iff {a N p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hex : ∃ i, a < i ∧ i ≤ N ∧ p ∣ i) (x : Index a N → ZMod p) :
    (Int.castRingHom (ZMod p)).mapMatrix (remainder a N) *ᵥ x = 0 ↔
      (∀ i : Index a N, ¬p ∣ i.val → x i = 0) ∧ ∑ i, x i = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [kernel_equations (by omega)]
  obtain ⟨k, hk, hck⟩ := exists_coords_ne_zero_mod ha hp hex
  have hcast (i : Index a N) := CharP.cast_eq_zero_iff (ZMod p) p i.val
  constructor
  · intro h
    have hs : ∑ i, x i = 0 := by
      have he := h k
      rw [(hcast k).mpr hk, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hck
    refine ⟨fun i hi => ?_, hs⟩
    have he := h i
    rw [hs, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ((hcast i).not.mpr hi)
  · rintro ⟨hx, hs⟩ i
    rw [hs, mul_zero]
    by_cases hd : p ∣ i.val
    · rw [(hcast i).mpr hd, zero_mul]
    · rw [hx i hd, mul_zero]

/-- If there are t multiples of p among the labels, the modular kernel has
p^(t-1) elements when one such label exceeds a. -/
theorem card_modular_kernel {a N p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hex : ∃ i, a < i ∧ i ≤ N ∧ p ∣ i) :
    Nat.card {x : Index a N → ZMod p //
      (Int.castRingHom (ZMod p)).mapMatrix (remainder a N) *ᵥ x = 0} =
      p ^ ((univ.filter (fun i : Index a N => p ∣ i.val)).card - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := univ.filter (fun i : Index a N => p ∣ i.val)
  have hP : P.Nonempty := by
    obtain ⟨i, hi, hiN, hd⟩ := hex
    exact ⟨⟨i, mem_Icc.mpr ⟨hi.le,hiN⟩⟩, mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  rw [← card_sumZeroSupported P hP]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  simpa [P] using modular_kernel_iff ha hp hex x

end RemainderTables
