import OMAReductions.R_oeis_a268084_R1
import Mathlib

namespace OeisA268084H1

open OMA.S_oeis_a268084

theorem infix_bound (A B u : List Bool) (hu : true ∉ u) (h : u <:+: A ++ true :: B) :
    u.length ≤ A.length ∨ u.length ≤ B.length := by
  obtain ⟨s, t, h⟩ := h
  rcases List.append_eq_append_iff.mp h with ⟨a', hA, -⟩ | ⟨c', hsu, hd⟩
  · left
    rw [hA]
    simp only [List.length_append]
    omega
  · rcases c' with _ | ⟨x, c''⟩
    · left
      have := congrArg List.length hsu
      simp at this
      omega
    · simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, hB⟩ := hd
      rcases List.append_eq_append_iff.mp hsu with ⟨a', -, hu'⟩ | ⟨c', -, hc⟩
      · exact absurd (by rw [hu']; simp) hu
      · rcases c' with _ | ⟨y, c3⟩
        · simp only [List.nil_append] at hc
          exact absurd (by rw [← hc]; simp) hu
        · simp only [List.cons_append, List.cons.injEq] at hc
          right
          rw [hB, hc.2]
          simp
          omega

theorem key (n : ℕ) (u : List Bool)
    (hu : u ∈ abSq (List.replicate ((n - 1) / 2) false ++
      true :: List.replicate (n - 1 - (n - 1) / 2) false)) :
    ∃ l ∈ Finset.Icc 1 (n / 4), List.replicate (2 * l) false = u := by
  obtain ⟨hinf, l, hl, hlen2, hp⟩ := hu
  have c1 : u.count true = (u.take l).count true + (u.take l).count true := by
    conv_lhs => rw [← List.take_append_drop l u]
    rw [List.count_append, hp.count_eq]
  have c2 : u.count true ≤ 1 := by
    have := hinf.sublist.count_le true
    simpa [List.count_replicate] using this
  have c0 : u.count true = 0 := by omega
  have hnot : true ∉ u := List.count_eq_zero.mp c0
  have hrep : u = List.replicate (2 * l) false := by
    rw [List.eq_replicate_iff]
    refine ⟨hlen2, fun x hx => ?_⟩
    cases x
    · rfl
    · exact absurd hx hnot
  have hb := infix_bound _ _ u hnot hinf
  simp only [List.length_replicate] at hb
  exact ⟨l, Finset.mem_Icc.mpr ⟨hl, by omega⟩, hrep.symm⟩

end OeisA268084H1

theorem OMA.solution : OMA.R_oeis_a268084_R1.H1 := by
  intro n hn
  have hlen : (List.replicate ((n - 1) / 2) false ++
      true :: List.replicate (n - 1 - (n - 1) / 2) false).length = n := by
    simp
    omega
  have hsub : OMA.S_oeis_a268084.abSq (List.replicate ((n - 1) / 2) false ++
      true :: List.replicate (n - 1 - (n - 1) / 2) false) ⊆
      (((Finset.Icc 1 (n / 4)).image fun l => List.replicate (2 * l) false : Finset (List Bool)) :
        Set (List Bool)) := by
    intro u hu
    obtain ⟨l, hl, h⟩ := OeisA268084H1.key n u hu
    rw [Finset.coe_image]
    exact ⟨l, hl, h⟩
  have hfin := (Finset.finite_toSet _).subset hsub
  have h1 : OMA.S_oeis_a268084.numDistinct (List.replicate ((n - 1) / 2) false ++
      true :: List.replicate (n - 1 - (n - 1) / 2) false) ≤ n / 4 := by
    unfold OMA.S_oeis_a268084.numDistinct
    calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ (Finset.Icc 1 (n / 4)).card := Finset.card_image_le
      _ = n / 4 := by simp
  have h2 : OMA.S_oeis_a268084.numNonequiv (List.replicate ((n - 1) / 2) false ++
      true :: List.replicate (n - 1 - (n - 1) / 2) false) ≤ n / 4 := by
    unfold OMA.S_oeis_a268084.numNonequiv
    exact le_trans (Set.ncard_image_le hfin) h1
  constructor
  · unfold OMA.S_oeis_a268084.minDistinct
    exact le_trans (Nat.sInf_le ⟨_, hlen, rfl⟩) h1
  · unfold OMA.S_oeis_a268084.minNonequiv
    exact le_trans (Nat.sInf_le ⟨_, hlen, rfl⟩) h2
