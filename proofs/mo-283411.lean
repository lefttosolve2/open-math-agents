import OMAStatements.S_mo_283411

open OMA.S_mo_283411

namespace OMA.P_mo_283411

theorem down {C : Type*} {step : C → C → Prop} {c : C} {n : ℕ}
    (h : HasTrace step c n) : ∀ m, m ≤ n → HasTrace step c m := by
  induction h with
  | zero c =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact HasTrace.zero c
  | next hs _ ih =>
    intro m hm
    rcases m with _ | k
    · exact HasTrace.zero _
    · exact HasTrace.next hs (ih k (by omega))

theorem transfer {C Q : Type*} {step : C → C → Prop} {edge : Q → Q → Prop}
    {region : C → Q}
    (h1 : ∀ c d, step c d → edge (region c) (region d))
    (h2 : ∀ c q, edge (region c) q → ∃ d, step c d ∧ region d = q)
    {c : C} {n : ℕ} (h : HasTrace step c n) :
    ∀ c', region c = region c' → HasTrace step c' n := by
  induction h with
  | zero c => intro c' _; exact HasTrace.zero c'
  | @next c d n hs _ ih =>
    intro c' hc
    have he := h1 c d hs
    rw [hc] at he
    obtain ⟨d', hd', hr⟩ := h2 c' (region d) he
    exact HasTrace.next hd' (ih d' hr.symm)

end OMA.P_mo_283411

open OMA.P_mo_283411 in
theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  intro C Q _ step edge region start h1 h2 hinf
  classical
  let U : C → Prop := fun c => ∀ n, HasTrace step c n
  have key : ∀ c, U c → ∃ d, step c d ∧ U d := by
    intro c hc
    have hd : ∀ n : ℕ, ∃ d, step c d ∧ HasTrace step d n := by
      intro n
      have := hc (n + 1)
      cases this with
      | next hs ht => exact ⟨_, hs, ht⟩
    choose g hg1 hg2 using hd
    obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber (fun n => region (g n))
    rw [Set.infinite_coe_iff] at hq
    obtain ⟨n0, hn0, -⟩ := hq.exists_gt 0
    refine ⟨g n0, hg1 n0, ?_⟩
    intro m
    obtain ⟨n, hn, hmn⟩ := hq.exists_gt m
    have hr : region (g n) = region (g n0) := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn hn0
      rw [hn, hn0]
    exact down (transfer h1 h2 (hg2 n) (g n0) hr) m (by omega)
  by_cases hs : U start
  · exfalso
    apply hinf
    let F : ℕ → {c // U c} := fun n =>
      Nat.rec ⟨start, hs⟩ (fun _ x => ⟨Classical.choose (key x.1 x.2),
        (Classical.choose_spec (key x.1 x.2)).2⟩) n
    refine ⟨fun n => (F n).1, rfl, ?_⟩
    intro n
    exact (Classical.choose_spec (key (F n).1 (F n).2)).1
  · have hex : ∃ N, ¬ HasTrace step start N := by
      simpa [U] using hs
    let N := Nat.find hex
    have hN : ¬ HasTrace step start N := Nat.find_spec hex
    have hN0 : N ≠ 0 := by
      intro h0
      apply hN
      rw [h0]
      exact HasTrace.zero start
    refine ⟨N - 1, ?_, ?_⟩
    · have := Nat.find_min hex (show N - 1 < N by omega)
      simpa using this
    · intro m hm
      by_contra hlt
      exact hN (down hm N (by omega))
