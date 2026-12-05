import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace RemainderTables

/-- The weighted partial sum of the Möbius function. -/
def weightedMoebius (N : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 N, (μ k : ℚ) / k

theorem weighted_moebius_inversion {N : ℕ} {f g : ℕ → ℚ}
    (h : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d = g n) :
    ∑ n ∈ Icc 1 N, f n / n =
      ∑ d ∈ Icc 1 N, (g d / d) * weightedMoebius (N / d) := by
  have hc : ∀ m n : ℕ, m ∣ n → n ∈ Set.Icc 1 N → m ∈ Set.Icc 1 N := by
    intro m n hmn hn
    have hn0 : 0 < n := hn.1
    exact ⟨Nat.pos_of_dvd_of_pos hmn hn0, (Nat.le_of_dvd hn0 hmn).trans hn.2⟩
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := f) (g := g) (Set.Icc 1 N) hc).mp
      (fun n _ hn => h n (mem_Icc.mpr hn))
  calc
    ∑ n ∈ Icc 1 N, f n / n =
        ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) * g x.2 / n := by
      refine sum_congr rfl fun n hn => ?_
      have hs := mem_Icc.mp hn
      rw [← inv n hs.1 hs]
      simp_rw [div_eq_mul_inv, sum_mul]
    _ = ∑ d ∈ Icc 1 N, (g d / d) * weightedMoebius (N / d) := by
      simp only [weightedMoebius, mul_sum]
      rw [sum_sigma' (Icc 1 N) Nat.divisorsAntidiagonal, sum_sigma' (Icc 1 N) (fun d => Icc 1 (N / d))]
      symm
      refine sum_bij (fun x _ => ⟨x.2 * x.1, (x.2, x.1)⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rcases mem_sigma.mp hx with ⟨hd, hk⟩
        have hd' := mem_Icc.mp hd
        have hk' := mem_Icc.mp hk
        have hp := Nat.mul_pos hk'.1 hd'.1
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.le_div_iff_mul_le hd'.1).mp hk'.2⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp.ne'⟩⟩
      · rintro ⟨d, k⟩ _ ⟨d', k'⟩ _ he
        have he' := congrArg (fun x : Sigma (fun _ : ℕ => ℕ × ℕ) => x.2) he
        injection he' with hk hd
        change k = k' at hk
        change d = d' at hd
        subst d'
        subst k'
        rfl
      · rintro ⟨n, k, d⟩ hx
        rcases mem_sigma.mp hx with ⟨hn, hkd⟩
        have hk := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hkd
        have hd := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hkd
        have hp := (Nat.mem_divisorsAntidiagonal.mp hkd).1
        refine ⟨⟨d, k⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd.bot_lt, ?_⟩,
          mem_Icc.mpr ⟨hk.bot_lt, (Nat.le_div_iff_mul_le hd.bot_lt).mpr ?_⟩⟩, ?_⟩
        · exact (Nat.le_of_dvd ((mem_Icc.mp hn).1) ⟨k, by rw [mul_comm]; exact hp.symm⟩).trans
            (mem_Icc.mp hn).2
        · exact hp.le.trans (mem_Icc.mp hn).2
        · change k * d = n at hp
          simp [hp]
      · rintro ⟨d, k⟩ _
        simp [Nat.cast_mul, mul_div_mul_comm, mul_comm]

/-- The Möbius sum for a divisor system on a consecutive interval. -/
theorem interval_moebius {a N : ℕ} (ha : 2 ≤ a) (haN : a ≤ N)
    (c : ↥(Icc a N) → ℚ)
    (hc : ∀ i : (Icc a N : Finset ℕ),
      (∑ j : (Icc a N : Finset ℕ), if j.val ∣ i.val then c j else 0)
        = if i.val = a then (a : ℚ) else 1) :
    1 - ∑ i : (Icc a N : Finset ℕ), c i / i.val =
      (∑ d ∈ Icc 1 (a - 1), weightedMoebius (N / d) / d) -
        ((a : ℚ) - 1) / a * weightedMoebius (N / a) := by
  let e (i : ℕ) : ℚ := if hi : i ∈ Icc a N then c ⟨i, hi⟩ else 0
  let δ (i : ℕ) : ℚ := if i = 1 then 1 else 0
  let g (i : ℕ) : ℚ := if i < a then 1 else if i = a then 1 - a else 0
  have he (i : ℕ) (hi : i ∈ Icc 1 N) :
      (∑ d ∈ i.divisors, e d) = if i < a then 0 else if i = a then (a : ℚ) else 1 := by
    have hi' := mem_Icc.mp hi
    by_cases hia : i < a
    · rw [if_pos hia]
      apply sum_eq_zero
      intro d hd
      have hda : d < a := (Nat.le_of_dvd hi'.1 (Nat.dvd_of_mem_divisors hd)).trans_lt hia
      unfold e
      exact dif_neg (fun hm => (not_le.mpr hda) (mem_Icc.mp hm).1)
    · rw [if_neg hia]
      let ii : (Icc a N : Finset ℕ) := ⟨i, mem_Icc.mpr ⟨Nat.le_of_not_gt hia, hi'.2⟩⟩
      rw [← hc ii]
      change _ = ∑ j : (Icc a N : Finset ℕ), if j.val ∣ i then c j else 0
      calc
        ∑ d ∈ i.divisors, e d = ∑ d ∈ Icc a N, if d ∣ i then e d else 0 := by
          rw [← sum_filter]
          symm
          refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, Nat.ne_of_gt hi'.1⟩)
            fun d hd hd' => ?_
          have hnmem : d ∉ Icc a N := fun h => hd' (mem_filter.mpr ⟨h, Nat.dvd_of_mem_divisors hd⟩)
          unfold e
          rw [dif_neg hnmem]
        _ = _ := by
          rw [← sum_attach]
          apply sum_congr rfl
          intro d _
          rw [show e d.val = c d by unfold e; rw [dif_pos d.property]]
  have hinv : ∀ i ∈ Icc 1 N, ∑ d ∈ i.divisors, (δ d - e d) = g i := by
    intro i hi
    rw [sum_sub_distrib, he i hi]
    have hi0 := (mem_Icc.mp hi).1
    have hm : 1 ∈ i.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hi0)
    simp only [δ, sum_ite_eq', hm, if_true]
    by_cases hlt : i < a
    · simp [g, hlt]
    · by_cases hEq : i = a <;> simp [g, hlt, hEq]
  have hw := weighted_moebius_inversion hinv
  have houter : ∑ d ∈ Icc 1 N, e d / (d : ℚ) =
      ∑ d : (Icc a N : Finset ℕ), c d / (d.val : ℚ) := by
    calc
      _ = ∑ d ∈ Icc a N, e d / (d : ℚ) := by
        symm
        refine sum_subset ?_ (fun d _ hd => by rw [show e d = 0 by unfold e; rw [dif_neg hd], zero_div])
        intro d hd
        have hp := mem_Icc.mp hd
        exact mem_Icc.mpr ⟨by omega, hp.2⟩
      _ = _ := by
        rw [← sum_attach]
        refine sum_congr rfl (fun d _ => ?_)
        rw [show e d.val = c d by unfold e; rw [dif_pos d.property]]
  have hdelta : ∑ d ∈ Icc 1 N, δ d / (d : ℚ) = 1 := by
    have hmem : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, by omega⟩
    simp [δ, ite_div, sum_ite_eq', hmem]
  simp only [sub_div, sum_sub_distrib, houter, hdelta] at hw
  rw [hw]
  have hrewrite (d : ℕ) (hd : 1 ≤ d) :
      g d / (d : ℚ) * weightedMoebius (N / d) =
        (if d ∈ Icc 1 (a - 1) then weightedMoebius (N / d) / d else 0) -
        (if d = a then ((a : ℚ) - 1) / a * weightedMoebius (N / a) else 0) := by
    by_cases hlt : d < a
    · have hm : d ∈ Icc 1 (a - 1) := mem_Icc.mpr ⟨hd, by omega⟩
      simp [g, hlt, ne_of_lt hlt, hm, div_eq_mul_inv, mul_comm]
    · have hm : d ∉ Icc 1 (a - 1) := fun hm => by have := (mem_Icc.mp hm).2; omega
      by_cases hea : d = a
      · subst d
        simp only [g, lt_self_iff_false, if_false, if_true, if_neg hm, zero_sub]
        ring
      · simp [g, hlt, hea, hm]
  rw [sum_congr rfl (fun d hd => hrewrite d (mem_Icc.mp hd).1), sum_sub_distrib]
  have has : a ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, haN⟩
  rw [sum_ite_eq', if_pos has, ← sum_filter]
  congr 1
  apply sum_congr
  · ext d
    simp only [mem_filter, mem_Icc]
    omega
  · intros
    rfl

end RemainderTables
