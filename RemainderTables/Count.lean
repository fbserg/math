import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

open Finset
open scoped BigOperators

namespace RemainderTables

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K]

/-- Once all other supported coordinates are chosen, the sum determines the last one. -/
noncomputable def sumZeroSupportedEquiv (P : Finset ι) {q : ι} (hq : q ∈ P) :
    {x : ι → K // (∀ i ∉ P, x i = 0) ∧ ∑ i, x i = 0} ≃ (↥(P.erase q) → K) := by
  classical
  let extend (f : ↥(P.erase q) → K) (i : ι) : K :=
    if hi : i ∈ P.erase q then f ⟨i, hi⟩ else 0
  have sum_extend (f : ↥(P.erase q) → K) :
      ∑ i ∈ univ.erase q, extend f i = ∑ i : ↥(P.erase q), f i := by
    calc
      _ = ∑ i ∈ P.erase q, extend f i := by
        symm
        apply sum_subset
        · intro i hi
          exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩
        · intro i _ hi
          rw [show extend f i = 0 by dsimp [extend]; rw [dif_neg hi]]
      _ = _ := by
        rw [← sum_attach]
        apply sum_congr rfl
        intro i _
        dsimp [extend]
        rw [dif_pos i.property]
  let extendZero (f : ↥(P.erase q) → K) (i : ι) : K :=
    if i = q then -∑ j : ↥(P.erase q), f j else extend f i
  refine
    { toFun := fun x i => x.val i.val
      invFun := fun f => ⟨extendZero f, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    have hne : i ≠ q := fun he => hi (he.symm ▸ hq)
    simp [extendZero, extend, hne, hi]
  · rw [← sum_erase_add _ _ (mem_univ q)]
    have he : ∑ i ∈ univ.erase q, extendZero f i = ∑ i ∈ univ.erase q, extend f i := by
      apply sum_congr rfl
      intro i hi
      simp [extendZero, (mem_erase.mp hi).1]
    rw [he, sum_extend]
    simp [extendZero]
  · intro x
    apply Subtype.ext
    funext i
    by_cases hiq : i = q
    · subst i
      have hx := x.property.2
      rw [← sum_erase_add _ _ (mem_univ q)] at hx
      have hs : ∑ i ∈ univ.erase q, extend (fun j => x.val j.val) i =
          ∑ i ∈ univ.erase q, x.val i := by
        apply sum_congr rfl
        intro i hi
        by_cases hp : i ∈ P
        · dsimp [extend]
          rw [if_pos (mem_erase.mpr ⟨(mem_erase.mp hi).1, hp⟩)]
        · simp [extend, hp, x.property.1 i hp]
      have hs' := (sum_extend (fun j => x.val j.val)).symm.trans hs
      change extendZero (fun j => x.val j.val) q = _
      rw [show extendZero (fun j => x.val j.val) q = -∑ j : ↥(P.erase q), x.val j.val by simp [extendZero], hs']
      exact (eq_neg_of_add_eq_zero_right hx).symm
    · by_cases hp : i ∈ P
      · change extendZero (fun j => x.val j.val) i = _
        simp only [extendZero, hiq, if_false, extend, dif_pos (mem_erase.mpr ⟨hiq, hp⟩)]
      · simp [extendZero, hiq, extend, hp, x.property.1 i hp]
  · intro f
    funext i
    change extendZero f i.val = f i
    simp only [extendZero, (mem_erase.mp i.property).1, if_false, extend, dif_pos i.property]

theorem card_sumZeroSupported {p : ℕ} [NeZero p] (P : Finset ι) (hP : P.Nonempty) :
    Nat.card {x : ι → ZMod p // (∀ i ∉ P, x i = 0) ∧ ∑ i, x i = 0} =
      p ^ (P.card - 1) := by
  obtain ⟨q, hq⟩ := hP
  classical
  rw [Nat.card_congr (sumZeroSupportedEquiv (K := ZMod p) P hq), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  simp [card_erase_of_mem hq]

end RemainderTables
