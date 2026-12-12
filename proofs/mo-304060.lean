import OMAStatements.S_mo_304060
import Mathlib

-- Problem: mo-304060
-- Upstream: https://mathoverflow.net/questions/304060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304060

open OMA.S_mo_304060

theorem zeroMap {K M N : Type} [Ring K] [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N)
    (h : Subsingleton M ∨ Subsingleton N) : f = 0 := by
  ext x
  rcases h with h | h
  · rw [h.elim x 0, map_zero, LinearMap.zero_apply]
  · exact h.elim _ _

theorem previousPage {K M A B N : Type} [Ring K]
    [AddCommGroup M] [AddCommGroup A] [AddCommGroup B] [AddCommGroup N]
    [Module K M] [Module K A] [Module K B] [Module K N]
    (f : M →ₗ[K] A) (g : B →ₗ[K] M)
    (e : N ≃ₗ[K] (LinearMap.ker f) ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype)
    (hf : f = 0) (hg : g = 0) (hN : Subsingleton N) : Subsingleton M := by
  have hquot := e.surjective.subsingleton
  have htop := Submodule.Quotient.subsingleton_iff.mp hquot
  have hzero (x : M) : x = 0 := by
    let y : LinearMap.ker f := ⟨x, by simp [hf]⟩
    have hy : y ∈ (LinearMap.range g).comap (LinearMap.ker f).subtype := by
      rw [htop]
      exact Submodule.mem_top
    change x ∈ LinearMap.range g at hy
    simpa [hg] using hy
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem compSurj {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type)
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (step : ∀ (r k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (k m : ℕ) (hs : ∀ r, 2 ≤ r → Function.Surjective (step r k)) :
    Function.Surjective (edgeComp K E step k m) := by
  induction m with
  | zero => exact fun x => ⟨x, rfl⟩
  | succ m ih => exact (hs (m + 2) (by omega)).comp ih

theorem compInj {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type)
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (step : ∀ (r k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (k m : ℕ) (hs : ∀ r, 2 ≤ r → r < m + 2 → Function.Injective (step r k)) :
    Function.Injective (edgeComp K E step k m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    exact (hs (m + 2) (by omega) (by omega)).comp (ih fun r hr hlt => hs r hr (by omega))

theorem prefixInj {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type)
    [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (step : ∀ (r k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (k m l : ℕ) (hl : l ≤ m) (hm : Function.Injective (edgeComp K E step k m)) :
    Function.Injective (edgeComp K E step k l) := by
  induction m with
  | zero => rwa [show l = 0 by omega]
  | succ m ih =>
    by_cases h : l = m + 1
    · rwa [h]
    · apply ih (by omega)
      intro x y heq
      apply hm
      change step (m + 2) k (edgeComp K E step k m x) =
        step (m + 2) k (edgeComp K E step k m y)
      rw [heq]

theorem filtrationEq {K M : Type} [Ring K] [AddCommGroup M] [Module K M]
    (P Q : Submodule K M) (hPQ : P ≤ Q) :
    Subsingleton (Q ⧸ P.comap Q.subtype) ↔ P = Q := by
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    apply le_antisymm hPQ
    intro x hx
    have hx' : (⟨x, hx⟩ : Q) ∈ P.comap Q.subtype := by
      rw [h]
      exact Submodule.mem_top
    exact hx'
  · rintro rfl
    ext x
    simp

theorem evalConstBij {I J : Type} [Subsingleton I] [Subsingleton J]
    (i : I) (j : J) : Function.Bijective (fun (v : I → ℤ) (_ : J) => v i) := by
  constructor
  · intro v w h
    funext a
    rw [Subsingleton.elim a i]
    exact congrFun h j
  · intro v
    refine ⟨fun _ => v j, ?_⟩
    funext a
    rw [Subsingleton.elim a j]

theorem hopfChecks :
    Function.Bijective (hopfDiff 2 0 1 2 0) ∧
     (∀ r p q, (hopfDiff r (p + r) (q - r + 1) (p + r + r) (q - r + 1 - r + 1)).comp
        (hopfDiff r p q (p + r) (q - r + 1)) = 0) ∧
     (∀ k : ℕ, k ≤ 1 → Function.Bijective (hopfEdge k)) ∧
     ¬ Function.Injective (hopfEdge 2) ∧
     ¬ Subsingleton (Fin (hopfDim 2 0 1) → ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (2 : ℕ) = 2 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 1 ∧ (2 : ℤ) = 2 ∧ (0 : ℤ) = 0 := by
      simp
    rw [hopfDiff, dif_pos h]
    exact evalConstBij (I := Fin 1) (J := Fin 1) 0 0
  · intro r p q
    unfold hopfDiff
    split_ifs with h₁ h₂ h₂
    · omega
    all_goals (ext v j; rfl)
  · intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [hopfEdge, dif_pos rfl]
      exact evalConstBij (I := Fin 1) (J := Fin 1) 0 0
    · have hsrc : Subsingleton (Fin (hopfDim 2 1 0) → ℤ) := by
        change Subsingleton (Fin 0 → ℤ)
        infer_instance
      have htgt : Subsingleton (Fin (hopfTotalDim 1) → ℤ) := by
        change Subsingleton (Fin 0 → ℤ)
        infer_instance
      exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  · intro hi
    have he : (fun _ : Fin (hopfDim 2 2 0) => (1 : ℤ)) = 0 :=
      hi (by simp [hopfEdge])
    have hn : (1 : ℤ) = 0 := congrFun he (⟨0, by decide⟩ : Fin (hopfDim 2 2 0))
    omega
  · intro hs
    have he : (fun _ : Fin (hopfDim 2 0 1) => (1 : ℤ)) = 0 := hs.elim _ _
    have hn : (1 : ℤ) = 0 := congrFun he (⟨0, by decide⟩ : Fin (hopfDim 2 0 1))
    omega

end OMA.Aux_mo_304060

open OMA.S_mo_304060 OMA.Aux_mo_304060

theorem OMA.solution : type_of% @OMA.S_mo_304060.main := by
  refine ⟨?_, hopfChecks⟩
  intro K instK E instAdd instMod d edgeStep H instH instModH edgeInc G
    hquad hpage hstep hinc hG₁ hGtop hGmono hGpage hrow n
  have hsurj (k m : ℕ) : Function.Surjective (edgeComp K E edgeStep k m) :=
    compSurj E edgeStep k m fun r hr => (hstep r k hr).1
  have hrows (q : ℤ) (hq : 1 ≤ q) (h : Subsingleton (E 2 0 q))
      (m : ℕ) (p : ℤ) : Subsingleton (E (m + 2) p q) := by
    induction m with
    | zero => exact hrow q hq h p
    | succ m ih =>
      have : Subsingleton (E (m + 2) p q) := ih
      obtain ⟨e⟩ := hpage (m + 2) p q (by omega)
      exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
  constructor
  · intro hv
    have hi (k : ℕ) (hk : k ≤ n + 1) :
        Function.Injective ((edgeInc k).comp (edgeComp K E edgeStep k k)) := by
      apply (hinc k).comp
      apply compInj
      intro r hr hrk
      apply LinearMap.ker_eq_bot.mp
      rw [(hstep r k hr).2, LinearMap.range_eq_bot]
      apply zeroMap
      left
      by_cases hkr : k < r
      · exact hquad _ _ _ (Or.inl (by omega))
      · have hre : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
        rw [hre]
        have hp := hrows _ (by omega) (hv (r - 1) (by omega) (by omega)) (r - 2) ((k : ℤ) - r)
        rwa [show r - 2 + 2 = r by omega] at hp
    refine ⟨fun k hk => ⟨hi k (by omega), ?_⟩, hi (n + 1) le_rfl⟩
    have hfil (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : G k j = G k (j + 1) := by
      apply (filtrationEq _ _ (hGmono k j hjk)).mp
      obtain ⟨e⟩ := hGpage k j hjk
      have : Subsingleton (E (k + 2) ((k : ℤ) - j) j) :=
        hrows j (by omega) (hv j hj (by omega)) k _
      exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
    have hconst (j : ℕ) (hj : j ≤ k) : G k 1 = G k (j + 1) := by
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (hfil (j + 1) (by omega) hj)
    have htop : LinearMap.range (edgeInc k) = ⊤ := by
      rw [← hG₁, hconst k le_rfl, hGtop]
    exact (LinearMap.range_eq_top.mp htop).comp (hsurj k k)
  · rintro ⟨hbij, hnext⟩
    have hinj (k : ℕ) (hk : k ≤ n + 1) :
        Function.Injective (edgeComp K E edgeStep k k) := by
      have hc : Function.Injective ((edgeInc k).comp (edgeComp K E edgeStep k k)) := by
        by_cases h : k ≤ n
        · exact (hbij k h).1
        · rwa [show k = n + 1 by omega]
      exact fun _ _ he => hc (congrArg (edgeInc k) he)
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq hqn
      have ht : G q 1 = ⊤ := by
        rw [hG₁]
        apply LinearMap.range_eq_top.mpr
        intro y
        obtain ⟨x, hx⟩ := (hbij q hqn).2 y
        exact ⟨edgeComp K E edgeStep q q x, hx⟩
      have hfil (j : ℕ) (hj : j ≤ q) : G q (j + 1) = ⊤ := by
        induction j with
        | zero => exact ht
        | succ j hj' =>
          exact top_unique (hj' (by omega) ▸ hGmono q (j + 1) hj)
      have hqfil : G q q = G q (q + 1) := by
        rw [hGtop]
        have he := hfil (q - 1) (by omega)
        rwa [show q - 1 + 1 = q by omega] at he
      have hlast : Subsingleton (E (q + 2) 0 q) := by
        obtain ⟨e⟩ := hGpage q q le_rfl
        have := (filtrationEq _ _ (hGmono q q le_rfl)).mpr hqfil
        have h := e.symm.injective
        simpa using (show Subsingleton (E (q + 2) ((q : ℤ) - q) q) from
          ⟨fun x y => h (Subsingleton.elim _ _)⟩)
      have hback (m : ℕ) (hm : m < q)
          (hs : Subsingleton (E (m + 1 + 2) 0 q)) : Subsingleton (E (m + 2) 0 q) := by
        let r := m + 2
        obtain ⟨e⟩ := hpage r 0 q (by dsimp [r]; omega)
        apply previousPage _ _ e _ _ hs
        · by_cases hr : r ≤ q
          · apply zeroMap
            right
            have he : (q : ℤ) - r + 1 = ((q - r + 1 : ℕ) : ℤ) := by omega
            rw [he]
            exact hrows _ (by omega) (ih (q - r + 1) (by dsimp [r] at *; omega)
              (by omega) (by dsimp [r] at *; omega)) m _
          · have hr' : r = q + 1 := by dsimp [r] at *; omega
            have hp : (0 : ℤ) + r = r := zero_add _
            have hq' : (q : ℤ) - r + 1 = 0 := by omega
            have hsi : Function.Injective (edgeStep r r) := by
              have hh := prefixInj E edgeStep r r (m + 1) (by dsimp [r]; omega)
                (hinj r (by omega))
              intro a b hab
              obtain ⟨x, rfl⟩ := hsurj r m a
              obtain ⟨y, rfl⟩ := hsurj r m b
              exact congrArg (edgeComp K E edgeStep r m) (hh hab)
            have hz := (hstep r r (by dsimp [r]; omega)).2
            rw [LinearMap.ker_eq_bot.mpr hsi] at hz
            have hd := LinearMap.range_eq_bot.mp hz.symm
            have hz₀ : (r : ℤ) - r = 0 := sub_self _
            have hz₁ : (r : ℤ) - 1 = q := by omega
            let dz (p t p' t' : ℤ) : Prop :=
              ∀ (hp' : p' = p + r) (ht' : t' = t - r + 1), d r p t p' t' hp' ht' = 0
            have hd' : dz ((r : ℤ) - r) ((r : ℤ) - 1) r 0 := fun _ _ => hd
            have hdout : dz 0 q (0 + r) ((q : ℤ) - r + 1) := by
              simpa only [hz₀, hz₁, hp, hq'] using hd'
            exact hdout rfl rfl
        · exact zeroMap _ (Or.inl (hquad _ _ _ (Or.inl (by dsimp [r]; omega))))
      have descend (j : ℕ) (hj : j ≤ q) : Subsingleton (E (q - j + 2) 0 q) := by
        induction j with
        | zero => simpa using hlast
        | succ j ih' =>
          have he : q - (j + 1) + 1 = q - j := by omega
          apply hback (q - (j + 1)) (by omega)
          simpa only [he] using ih' (by omega)
      simpa using descend q le_rfl
