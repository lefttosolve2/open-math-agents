import OMAStatements.S_mo_362493
import Mathlib.Tactic.Positivity

open Filter Real OMA.S_mo_362493

private lemma comparePow (a b r s : ℝ) (ha : 0 < a)
    (bound : ∀ n : ℕ, 0 < n → a*(n:ℝ)^r ≤ b*(n:ℝ)^s) : r ≤ s := by
  by_contra! h
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,hn,hp⟩ := ((ht.eventually (eventually_gt_atTop (b/a))).and
    (eventually_gt_atTop (0:ℕ))).exists
  change b/a < (n:ℝ)^(r-s) at hn
  rw [Real.rpow_sub (by positivity : 0 < (n:ℝ)),div_lt_div_iff₀ ha (by positivity)] at hn
  linarith [bound n hp]

theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  refine ⟨?_,?_,?_⟩
  · intro E F _ _ _ _ _ e
    haveI : LocallyCompactSpace E := e.locallyCompactSpace_iff.mpr inferInstance
    exact FiniteDimensional.of_locallyCompactSpace ℝ
  · intro E F _ _ _ _ e f
    exact ⟨e.repr.trans f.repr.symm,fun x => f.repr.apply_symm_apply _⟩
  · intro H _ _ p a b hp ha h
    have both (v : ℕ → H) (n : ℕ) (hv : ∀ i < n, a ≤ ‖v i‖^2 ∧ ‖v i‖^2 ≤ b) :
        (∃ z ∈ sums v n, ‖z‖^2 ≤ b*n) ∧ (∃ z ∈ sums v n, a*n ≤ ‖z‖^2) := by
      induction n with
      | zero => simp [sums]
      | succ n ih =>
        obtain ⟨⟨x,hx,lx⟩,⟨y,hy,ly⟩⟩ := ih (fun i hi => hv i (by omega))
        obtain ⟨l,u⟩ := hv n (by omega)
        push_cast
        constructor
        · by_cases c : ‖x+v n‖^2 ≤ b*(n+1)
          · exact ⟨_,⟨x,hx,Or.inl rfl⟩,c⟩
          · exact ⟨x-v n,⟨x,hx,Or.inr rfl⟩,by linarith [parallelogram_law_with_norm ℝ x (v n)]⟩
        · by_cases c : a*(n+1) ≤ ‖y+v n‖^2
          · exact ⟨_,⟨y,hy,Or.inl rfl⟩,c⟩
          · exact ⟨y-v n,⟨y,hy,Or.inr rfl⟩,by linarith [parallelogram_law_with_norm ℝ y (v n)]⟩
    have bounds (n : ℕ) (hn : 0 < n) :
        a*(n:ℝ)^(2/p) ≤ b*(n:ℝ)^(1:ℝ) ∧ a*(n:ℝ)^(1:ℝ) ≤ b*(n:ℝ)^(2/p) := by
      obtain ⟨v,hv,hs⟩ := h n hn
      obtain ⟨⟨x,hx,lx⟩,⟨y,hy,ly⟩⟩ := both v n hv
      rw [Real.rpow_one]
      exact ⟨(hs x hx).1.trans lx,ly.trans (hs y hy).2⟩
    have eq := le_antisymm (comparePow a b _ _ ha (fun n hn => (bounds n hn).1))
      (comparePow a b _ _ ha (fun n hn => (bounds n hn).2))
    linarith [(div_eq_iff hp.ne').mp eq]
