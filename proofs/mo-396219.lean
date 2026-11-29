import OMAStatements.S_mo_396219

namespace OMA.P_mo_396219

open OMA.S_mo_396219

private theorem criterion {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : LoopPair K V) :
    PairSimple p ↔ Passes p := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v hv
    have inc (k : ℕ) : orbitSpan p v k ≤ orbitSpan p v (k + 1) := le_sup_left
    have mem (k : ℕ) : v ∈ orbitSpan p v k := by
      induction k with
      | zero => exact Submodule.subset_span (Set.mem_singleton v)
      | succ k ih => exact inc k ih
    have growth (k : ℕ) : orbitSpan p v k ≠ ⊤ →
        k ≤ Module.finrank K (orbitSpan p v k) := by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro ht
        have hp : orbitSpan p v k ≠ ⊤ :=
          fun e => ht (top_unique (e.ge.trans (inc k)))
        have hlt : orbitSpan p v k < orbitSpan p v (k + 1) := by
          apply lt_of_le_of_ne (inc k)
          intro e
          have hs : orbitSpan p v k ⊔
              ((orbitSpan p v k).map p.1 ⊔ (orbitSpan p v k).map p.2)
              ≤ orbitSpan p v k := e.ge
          obtain ⟨ha, hb⟩ := sup_le_iff.mp (sup_le_iff.mp hs).2
          rcases h.2 _ ha hb with hbot | htop
          · have hm := mem k
            rw [hbot] at hm
            exact hv (by simpa using hm)
          · exact hp htop
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (ih hp) (Submodule.finrank_lt_finrank_of_lt hlt))
    by_contra ht
    have hlt : orbitSpan p v (Module.finrank K V) < ⊤ := lt_of_le_of_ne le_top ht
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    exact (not_lt_of_ge (growth _ ht)) (by simpa using hd)
  · rintro ⟨hn, test⟩
    refine ⟨hn, ?_⟩
    intro S ha hb
    by_cases hex : ∃ v : V, v ∈ S ∧ v ≠ 0
    · obtain ⟨v, hS, hv⟩ := hex
      right
      have sub (k : ℕ) : orbitSpan p v k ≤ S := by
        induction k with
        | zero => exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hS)
        | succ k ih =>
          apply sup_le ih
          apply sup_le
          · rintro _ ⟨x, hx, rfl⟩
            exact ha ⟨x, ih hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩
            exact hb ⟨x, ih hx, rfl⟩
      exact top_unique ((test v hv).ge.trans (sub _))
    · left
      refine le_antisymm ?_ bot_le
      intro v hv
      have hz : v = 0 := by
        by_contra h
        exact hex ⟨v, hv, h⟩
      simp [hz]

private theorem coordinates {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : LoopPair K V) (hp : PairSimple p) :
    ∃ c : LoopPair K (Fin (Module.finrank K V) → K), Passes c ∧ PairIso p c := by
  classical
  let E := Fin (Module.finrank K V) → K
  let e : V ≃ₗ[K] E := (Module.finBasis K V).equivFun
  let conj (a : V →ₗ[K] V) : E →ₗ[K] E :=
    (e.toLinearMap.comp a).comp e.symm.toLinearMap
  have comm (a : V →ₗ[K] V) (x : V) : e (a x) = conj a (e x) := by
    simp [conj]
  let c : LoopPair K E := (conj p.1, conj p.2)
  refine ⟨c, (criterion c).mp ?_, ⟨e, comm p.1, comm p.2⟩⟩
  constructor
  · rcases hp.1 with ⟨⟨x, y, hxy⟩⟩
    exact ⟨⟨e x, e y, fun h => hxy (e.injective h)⟩⟩
  · intro S h₁ h₂
    let T : Submodule K V := S.comap e.toLinearMap
    have stable (a : V →ₗ[K] V) (ha : S.map (conj a) ≤ S) : T.map a ≤ T := by
      rintro _ ⟨x, hx, rfl⟩
      change e (a x) ∈ S
      rw [comm a x]
      exact ha ⟨e x, hx, rfl⟩
    rcases hp.2 T (stable p.1 h₁) (stable p.2 h₂) with h | h
    · left
      refine le_antisymm ?_ bot_le
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ T := hy
      rw [h] at hx
      have hz : x = 0 := by simpa using hx
      simp [hz]
    · right
      apply top_unique
      intro y _
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ T := by simp [h]
      exact hx

private theorem isoTest {K : Type*} {V : Type*} {W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : LoopPair K V) (q : LoopPair K W) (hp : PairSimple p) (hq : PairSimple q) :
    PairIso p q ↔ ∃ f : V →ₗ[K] W, f ≠ 0 ∧ Intertwines p q f := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.toLinearMap, ?_, he⟩
    intro hz
    rcases hp.1 with ⟨⟨x, y, hxy⟩⟩
    apply hxy
    apply e.injective
    change e.toLinearMap x = e.toLinearMap y
    rw [hz] <;> rfl
  · rintro ⟨f, hne, hf⟩
    have ker_stable (a : V →ₗ[K] V) (b : W →ₗ[K] W)
        (hc : ∀ x, f (a x) = b (f x)) : (LinearMap.ker f).map a ≤ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      change f x = 0 at hx
      change f (a x) = 0
      rw [hc x, hx, map_zero]
    have range_stable (a : V →ₗ[K] V) (b : W →ₗ[K] W)
        (hc : ∀ x, f (a x) = b (f x)) : (LinearMap.range f).map b ≤ LinearMap.range f := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr ⟨a x, hc x⟩
    have hk : LinearMap.ker f = ⊥ := by
      rcases hp.2 _ (ker_stable p.1 q.1 hf.1) (ker_stable p.2 q.2 hf.2) with h | h
      · exact h
      · exfalso
        apply hne
        apply LinearMap.ext
        intro x
        have hx : x ∈ LinearMap.ker f := by simp [h]
        exact hx
    have hr : LinearMap.range f = ⊤ := by
      rcases hq.2 _ (range_stable p.1 q.1 hf.1) (range_stable p.2 q.2 hf.2) with h | h
      · exfalso
        apply hne
        apply LinearMap.ext
        intro x
        have hx : f x ∈ LinearMap.range f := LinearMap.mem_range.mpr ⟨x, rfl⟩
        rw [h] at hx
        simpa using hx
      · exact h
    exact ⟨LinearEquiv.ofBijective f
      ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩, hf⟩

end OMA.P_mo_396219

open OMA.P_mo_396219 in
theorem OMA.solution : type_of% @OMA.S_mo_396219.main := by
  intro K V W _ _ _ _ _ _ _ p q
  exact ⟨criterion p, coordinates p,
    fun hp hq => isoTest p q ((criterion p).mpr hp) ((criterion q).mpr hq)⟩
