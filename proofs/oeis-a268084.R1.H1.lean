import OMAReductions.R_oeis_a268084_R1

/-!
# Upper bound for OEIS A268084

For `n ≥ 1`, let `a = (n - 1) / 2`, `b = n - 1 - a`, and `w = 0^a 1 0^b`.
Any abelian square factor `u` of `w` has an even number of `true` entries (since its two halves
are permutations of each other), whereas `w` has only one `true`, so `u` contains no `true`.
Hence `u` is a block of `2 * l` zeros (`1 ≤ l`) lying entirely in `0^a` or `0^b`, so
`2 * l ≤ max a b = n / 2` and `l ≤ n / 4`. Thus `numDistinct w ≤ n / 4` and
`numNonequiv w ≤ numDistinct w ≤ n / 4`.
-/

namespace OMA.OeisA268084H1

open OMA.S_oeis_a268084

private lemma count_true_of_isAbSq {u : List Bool} (hu : IsAbSq u) :
    Even (u.count true) := by
  obtain ⟨l, _, hlen, hperm⟩ := hu
  have hsplit : u.take l ++ u.drop l = u := List.take_append_drop l u
  have hc : u.count true = (u.take l).count true + (u.drop l).count true := by
    conv_lhs => rw [← hsplit]
    rw [List.count_append]
  rw [hc, hperm.count_eq]
  exact ⟨(u.drop l).count true, rfl⟩

private lemma not_mem_true_of_sublist_one_true {u w : List Bool}
    (hsub : u <:+: w) (hw : w.count true = 1) (heven : Even (u.count true)) :
    true ∉ u := by
  obtain ⟨s, t, rfl⟩ := hsub
  have hle : u.count true ≤ (s ++ u ++ t).count true := by
    simp only [List.count_append]
    omega
  rw [hw] at hle
  rcases heven with ⟨k, hk⟩
  have hz : u.count true = 0 := by omega
  exact List.count_eq_zero.mp hz

private lemma eq_replicate_false_of_not_mem_true {u : List Bool} (h : true ∉ u) :
    u = List.replicate u.length false := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_replicate]
  cases hval : u[i]
  · rfl
  · exfalso
    apply h
    rw [← hval]
    exact List.getElem_mem hi

private lemma length_le_of_infix_zero_one_zero {a b : ℕ} {u : List Bool}
    (hsub : u <:+: List.replicate a false ++ [true] ++ List.replicate b false)
    (htrue : true ∉ u) :
    u.length ≤ max a b := by
  obtain ⟨s, t, hEq⟩ := hsub
  have hlen : s.length + u.length + t.length = a + 1 + b := by
    have := congrArg List.length hEq
    simp only [List.length_append, List.length_replicate, List.length_singleton] at this
    omega
  have hget : (s ++ u ++ t)[a]? = some true := by
    rw [hEq, List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  by_cases hsa : s.length + u.length ≤ a
  · omega
  · have hlt : a < s.length := by
      by_contra hge
      have hau : a - s.length < u.length := by omega
      have hmem : u[a - s.length]? = some true := by
        rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_right (by omega)] at hget
        exact hget
      apply htrue
      exact List.mem_of_getElem? hmem
    omega

end OMA.OeisA268084H1

theorem OMA.solution : OMA.R_oeis_a268084_R1.H1 := by
  open OMA.S_oeis_a268084 OMA.OeisA268084H1 in
  intro n hn
  let a : ℕ := (n - 1) / 2
  let b : ℕ := n - 1 - a
  let w : List Bool := List.replicate a false ++ [true] ++ List.replicate b false
  have hw_len : w.length = n := by
    simp only [w, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hw_count : w.count true = 1 := by
    simp [w, List.count_replicate]
  have hmax : max a b = n / 2 := by
    dsimp [a, b]
    omega
  have hsub : abSq w ⊆
      (((Finset.Icc 1 (n / 4)).image (fun l => List.replicate (2 * l) false) : Finset (List Bool)) :
        Set (List Bool)) := by
    intro u ⟨hinf, hab⟩
    have hnt : true ∉ u :=
      not_mem_true_of_sublist_one_true hinf hw_count (count_true_of_isAbSq hab)
    have hulen : u.length ≤ n / 2 := by
      rw [← hmax]
      exact length_le_of_infix_zero_one_zero hinf hnt
    obtain ⟨l, hl0, hlen2, _⟩ := hab
    have hu_eq : u = List.replicate (2 * l) false := by
      rw [← hlen2]
      exact eq_replicate_false_of_not_mem_true hnt
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
    exact ⟨l, ⟨by omega, by omega⟩, hu_eq.symm⟩
  have hfin : (abSq w).Finite := (Finset.finite_toSet _).subset hsub
  have hnd : numDistinct w ≤ n / 4 := by
    unfold numDistinct
    calc
      (abSq w).ncard ≤
          (((Finset.Icc 1 (n / 4)).image (fun l => List.replicate (2 * l) false) : Finset (List Bool)) :
            Set (List Bool)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.Icc 1 (n / 4)).image (fun l => List.replicate (2 * l) false)).card :=
        Set.ncard_coe_finset _
      _ ≤ (Finset.Icc 1 (n / 4)).card := Finset.card_image_le
      _ = n / 4 := by simp
  have hnn : numNonequiv w ≤ n / 4 := by
    unfold numNonequiv
    exact (Set.ncard_image_le hfin).trans hnd
  constructor
  · unfold minDistinct
    exact (Nat.sInf_le (show numDistinct w ∈ {k : ℕ | ∃ w : List Bool, w.length = n ∧ numDistinct w = k} from ⟨w, hw_len, rfl⟩)).trans hnd
  · unfold minNonequiv
    exact (Nat.sInf_le (show numNonequiv w ∈ {k : ℕ | ∃ w : List Bool, w.length = n ∧ numNonequiv w = k} from ⟨w, hw_len, rfl⟩)).trans hnn
