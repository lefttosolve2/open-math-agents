import OMAStatements.S_mo_449594

/-!
# Disproof of MathOverflow 449594

Although every frame `A_n(x)` (`n ≥ 4`, `2 ≤ x ≤ n - 2`) satisfies Requirement 1 (verified below as
`satisfiesBranchingCondition_frameA`), the constructed family `{A_n(x)}` fails Requirement 2: there
is a single explicit 8-variable intuitionistic propositional formula `sepFormula` that is refuted
in `A_n(x)` for all `n ≥ 4` and all `2 ≤ x ≤ n - 2`, yet is valid in `C_n(s)` for all `n ≥ 4` and
all `1 ≤ s ≤ n - 2`.

With variables `p₀, p₁, p₂, p₃` and `q₀, q₁, q₂, q₃`, put `P_k = ⋀_{r ≠ k} p_r`,
`Q_l = ⋀_{r ≠ l} q_r`, `B = ⋀_r q_r`, `α_k = P_k → p_k`, and `β_l = Q_l → q_l`, and define

`sepFormula := (G₂ ∧ G₃ ∧ G₄) → ⋁_{l=0}^3 β_l`,

where `G₂ = ⋀_{l,k} ((Q_l → α_k) → β_l)`, `G₃ = B → ⋁_k P_k`, and `G₄ = (⋁_k P_k) → B`.

* In `A_n(x)`, level `x` and level `x - 1` form two 4-element antichains joined by a complete
  bipartite covering relation `K_{4,4}` with no intermediate worlds. Assigning `p_k` to hold
  strictly above level `x - 1` and on `{(x - 1, j) | j ≠ k}`, and `q_l` to hold strictly above
  level `x` and on `{(x, j) | j ≠ l}`, forces `G₂ ∧ G₃ ∧ G₄` globally while refuting every `β_l` at
  the root `(n - 1, 0)`.
* In `C_n(s)`, any refutation of `sepFormula` produces a 4-element antichain `w₀, w₁, w₂, w₃` of
  minimal-level refutation points of `β₀, β₁, β₂, β₃`, each strictly seeing a refutation point
  `u_{l,k}` of `α_k` for all `k ∈ {0, 1, 2, 3}`. Letting `i_w = min_l fst(w_l)`, one shows
  `2 ≤ i_w ≤ n - 2` and `i_w ≠ s`, and analyzes level `m = i_w - 1`:
  - if `m = s`, the bottleneck `(s, 0)` forces `B`, hence some `P_{k₀}` by `G₃`, propagating `p_{k₁}`
    (`k₁ ≠ k₀`) to `u_{l₀, k₁}`, a contradiction;
  - if `m ≠ s`, every `(m, t)` (`t < 4`) is strictly above some `w_l` and hence forces some
    `P_{f(t)}`. Since `w_{l₀}` has only `3` immediate successors in the crown layer `m`, some
    `u_{l₀, k*}` lies at level `< m`, forcing `f(t) = k*` for at least `3` values of `t`. Then all
    three remaining indices `k' ≠ k*` must share the single leftover node at level `m`,
    contradicting pairwise distinctness of `u_{l₀, k'}`.
-/

namespace Mo449594Disproof

open OMA.S_mo_449594

/-! ### Derived connectives and the 8-variable separating formula -/

def fTop {m : ℕ} : Formula m := .imp .bot .bot

def bigAnd {m : ℕ} : List (Formula m) → Formula m
  | [] => fTop
  | φ :: L => .and φ (bigAnd L)

def bigOr {m : ℕ} : List (Formula m) → Formula m
  | [] => .bot
  | φ :: L => .or φ (bigOr L)

theorem forces_fTop (F : KripkeFrame) {m : ℕ} (V : Fin m → F.World → Prop) (w : F.World) :
    Forces F V w fTop :=
  fun _ _ h => h

theorem forces_bigAnd (F : KripkeFrame) {m : ℕ} (V : Fin m → F.World → Prop) (w : F.World)
    (L : List (Formula m)) :
    Forces F V w (bigAnd L) ↔ ∀ φ ∈ L, Forces F V w φ := by
  induction L with
  | nil => simp [bigAnd, forces_fTop]
  | cons φ L ih => simp [bigAnd, Forces, ih]

theorem forces_bigOr (F : KripkeFrame) {m : ℕ} (V : Fin m → F.World → Prop) (w : F.World)
    (L : List (Formula m)) :
    Forces F V w (bigOr L) ↔ ∃ φ ∈ L, Forces F V w φ := by
  induction L with
  | nil => simp [bigOr, Forces]
  | cons φ L ih => simp [bigOr, Forces, ih]

def fin4List : List (Fin 4) := [0, 1, 2, 3]

theorem mem_fin4List (k : Fin 4) : k ∈ fin4List := by
  fin_cases k <;> simp [fin4List]

def pIdx (k : Fin 4) : Fin 8 := ⟨k.1, by omega⟩
def qIdx (l : Fin 4) : Fin 8 := ⟨l.1 + 4, by omega⟩

def formP (k : Fin 4) : Formula 8 :=
  bigAnd ((fin4List.filter (fun r => r != k)).map (fun r => .var (pIdx r)))

def formQ (l : Fin 4) : Formula 8 :=
  bigAnd ((fin4List.filter (fun r => r != l)).map (fun r => .var (qIdx r)))

def formB : Formula 8 :=
  bigAnd (fin4List.map (fun r => .var (qIdx r)))

def formUnionP : Formula 8 :=
  bigOr (fin4List.map formP)

def formAlpha (k : Fin 4) : Formula 8 :=
  .imp (formP k) (.var (pIdx k))

def formBeta (l : Fin 4) : Formula 8 :=
  .imp (formQ l) (.var (qIdx l))

def formG2 : Formula 8 :=
  bigAnd (fin4List.flatMap (fun l =>
    fin4List.map (fun k => .imp (.imp (formQ l) (formAlpha k)) (formBeta l))))

def formG3 : Formula 8 :=
  .imp formB formUnionP

def formG4 : Formula 8 :=
  .imp formUnionP formB

/-- Explicit 8-variable formula separating every `A_n(x)` from every `C_n(s)`. -/
def sepFormula : Formula 8 :=
  .imp (.and formG2 (.and formG3 formG4)) (bigOr (fin4List.map formBeta))

theorem forces_formP (F : KripkeFrame) (V : Fin 8 → F.World → Prop) (w : F.World) (k : Fin 4) :
    Forces F V w (formP k) ↔ ∀ r : Fin 4, r ≠ k → V (pIdx r) w := by
  simp [formP, forces_bigAnd, Forces, mem_fin4List]

theorem forces_formQ (F : KripkeFrame) (V : Fin 8 → F.World → Prop) (w : F.World) (l : Fin 4) :
    Forces F V w (formQ l) ↔ ∀ r : Fin 4, r ≠ l → V (qIdx r) w := by
  simp [formQ, forces_bigAnd, Forces, mem_fin4List]

theorem forces_formB (F : KripkeFrame) (V : Fin 8 → F.World → Prop) (w : F.World) :
    Forces F V w formB ↔ ∀ r : Fin 4, V (qIdx r) w := by
  simp [formB, forces_bigAnd, Forces, mem_fin4List]

theorem forces_formUnionP (F : KripkeFrame) (V : Fin 8 → F.World → Prop) (w : F.World) :
    Forces F V w formUnionP ↔ ∃ k : Fin 4, Forces F V w (formP k) := by
  simp [formUnionP, forces_bigOr, mem_fin4List]

theorem forces_formG2 (F : KripkeFrame) (V : Fin 8 → F.World → Prop) (w : F.World) :
    Forces F V w formG2 ↔
      ∀ l k : Fin 4, Forces F V w (.imp (.imp (formQ l) (formAlpha k)) (formBeta l)) := by
  simp only [formG2, forces_bigAnd, List.mem_flatMap, List.mem_map]
  constructor
  · intro h l k
    exact h _ ⟨l, mem_fin4List l, k, mem_fin4List k, rfl⟩
  · rintro h _ ⟨l, _, k, _, rfl⟩
    exact h l k

theorem forces_mono (F : KripkeFrame) {m : ℕ} {V : Fin m → F.World → Prop}
    (hV : IsHereditary F V) (φ : Formula m) {u v : F.World} (huv : F.rel u v) :
    Forces F V u φ → Forces F V v φ := by
  induction φ with
  | var p => exact hV p huv
  | bot => exact id
  | and φ ψ ihφ ihψ => exact fun h => ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact fun h => h.elim (fun h₁ => .inl (ihφ h₁)) (fun h₂ => .inr (ihψ h₂))
  | imp φ ψ _ _ => exact fun h z hvz => h z (F.trans huv hvz)

/-! ### Finite pigeonhole helpers on `Fin 4` -/

theorem fin4_0_ne_1 : (0 : Fin 4) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
theorem fin4_0_ne_2 : (0 : Fin 4) ≠ 2 := fun h => by have := congrArg Fin.val h; omega
theorem fin4_1_ne_2 : (1 : Fin 4) ≠ 2 := fun h => by have := congrArg Fin.val h; omega

theorem exists_fin4_ne_two (a b : ℕ) : ∃ t : Fin 4, t.1 ≠ a ∧ t.1 ≠ b := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  omega

theorem exists_fin4_ne (k : Fin 4) : ∃ k' : Fin 4, k' ≠ k := by
  by_cases h : k = 0
  · exact ⟨1, fun h1 => fin4_0_ne_1 (h.symm.trans h1.symm)⟩
  · exact ⟨0, fun h0 => h h0.symm⟩

theorem exists_two_fin4_ne (k : Fin 4) :
    ∃ k₁ k₂ : Fin 4, k₁ ≠ k ∧ k₂ ≠ k ∧ k₁ ≠ k₂ := by
  obtain ⟨t₁, ht₁, _⟩ := exists_fin4_ne_two k.1 k.1
  obtain ⟨t₂, ht₂, h12⟩ := exists_fin4_ne_two k.1 t₁.1
  exact ⟨t₁, t₂, fun h => ht₁ (congrArg Fin.val h), fun h => ht₂ (congrArg Fin.val h),
    fun h => h12 (congrArg Fin.val h).symm⟩

theorem not_inj_fin4_avoid {f : Fin 4 → Fin 4} {c : Fin 4} (hf : ∀ k, f k ≠ c) :
    ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ f k₁ = f k₂ := by
  by_contra h
  push Not at h
  have hinj : Function.Injective f := fun a b hab =>
    by_contra fun hne => h a b hne hab
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨k, hk⟩ := hsurj c
  exact hf k hk

theorem not_inj_fin4_le_one {f : Fin 4 → ℕ} (hf : ∀ k, f k ≤ 1) :
    ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ f k₁ = f k₂ := by
  by_contra h
  push Not at h
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h01 := h 0 1 fin4_0_ne_1
  have h02 := h 0 2 fin4_0_ne_2
  have h12 := h 1 2 fin4_1_ne_2
  omega

/-! ### Explicit accessibility characterizations for `frameA` and `frameC` -/

theorem worldA_fst_le {n : ℕ} (hn : 4 ≤ n) (u : WorldA n) : u.1.1 ≤ n - 1 := by
  rcases u.2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega

theorem relA_two_step {n x : ℕ} (hn : 4 ≤ n) :
    ∀ (d : ℕ) (u v : WorldA n), 2 ≤ d → u.1.1 = v.1.1 + d →
      (frameA n x).rel u v := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ d ih =>
    intro u v hd huv
    have hu_le : u.1.1 ≤ n - 1 := worldA_fst_le hn u
    by_cases hd2 : d = 1
    · subst hd2
      obtain ⟨t, htu, htv⟩ := exists_fin4_ne_two u.1.2 v.1.2
      let z : WorldA n := ⟨(v.1.1 + 1, t.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      have huz : EdgeA n x u z := ⟨by omega, Or.inr (Or.inr (Or.inr htu.symm))⟩
      have hzv : EdgeA n x z v := ⟨rfl, Or.inr (Or.inr (Or.inr htv))⟩
      exact (Relation.ReflTransGen.single huz).tail hzv
    · have hd' : 2 ≤ d := by omega
      obtain ⟨t, htu, _⟩ := exists_fin4_ne_two u.1.2 0
      let z : WorldA n := ⟨(v.1.1 + d, t.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      have huz : EdgeA n x u z := ⟨by omega, Or.inr (Or.inr (Or.inr htu.symm))⟩
      exact (Relation.ReflTransGen.single huz).trans (ih z v hd' rfl)

theorem relA_iff {n x : ℕ} (hn : 4 ≤ n) (u v : WorldA n) :
    (frameA n x).rel u v ↔ u = v ∨ v.1.1 + 2 ≤ u.1.1 ∨ EdgeA n x u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      have hstep : b.1.1 = c.1.1 + 1 := hbc.1
      rcases ih with rfl | h2 | hab
      · exact Or.inr (Or.inr hbc)
      · exact Or.inr (Or.inl (by omega))
      · have : u.1.1 = b.1.1 + 1 := hab.1
        exact Or.inr (Or.inl (by omega))
  · rintro (rfl | h2 | hedge)
    · exact Relation.ReflTransGen.refl
    · exact relA_two_step hn (u.1.1 - v.1.1) u v (by omega) (by omega)
    · exact Relation.ReflTransGen.single hedge

theorem relA_fst_lt_of_ne {n x : ℕ} (hn : 4 ≤ n) {u v : WorldA n}
    (h : (frameA n x).rel u v) (hne : u ≠ v) : v.1.1 < u.1.1 := by
  rw [relA_iff hn] at h
  rcases h with rfl | h2 | ⟨h1, _⟩
  · exact absurd rfl hne
  · omega
  · omega

theorem strictRelA_iff {n x : ℕ} (hn : 4 ≤ n) (u v : (frameA n x).World) :
    StrictRel (frameA n x) u v ↔ v.1.1 + 2 ≤ u.1.1 ∨ EdgeA n x u v := by
  unfold StrictRel
  rw [relA_iff hn u v, relA_iff hn v u]
  constructor
  · rintro ⟨rfl | h2 | he, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact Or.inl h2
    · exact Or.inr he
  · intro h
    refine ⟨Or.inr h, ?_⟩
    have hlt : v.1.1 < u.1.1 := by rcases h with h2 | ⟨h1, _⟩ <;> omega
    rintro (heq | h2 | ⟨h1, _⟩)
    · have : v.1.1 = u.1.1 := congrArg (fun q : WorldA n => q.1.1) heq
      omega
    · omega
    · omega

theorem coversA_iff {n x : ℕ} (hn : 4 ≤ n) (u v : (frameA n x).World) :
    Covers (frameA n x) u v ↔ EdgeA n x u v := by
  unfold Covers
  constructor
  · rintro ⟨huv, hno⟩
    rcases (strictRelA_iff hn u v).mp huv with h2 | he
    · exfalso
      have hu_le : u.1.1 ≤ n - 1 := worldA_fst_le hn u
      obtain ⟨t, htu, htv⟩ := exists_fin4_ne_two u.1.2 v.1.2
      let z : (frameA n x).World :=
        ⟨(u.1.1 - 1, t.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      have huz : StrictRel (frameA n x) u z :=
        (strictRelA_iff hn u z).mpr (Or.inr ⟨by dsimp [z]; omega,
          Or.inr (Or.inr (Or.inr htu.symm))⟩)
      have hzv : StrictRel (frameA n x) z v := by
        rw [strictRelA_iff hn]
        by_cases h1 : u.1.1 = v.1.1 + 2
        · exact Or.inr ⟨by dsimp [z]; omega, Or.inr (Or.inr (Or.inr htv))⟩
        · exact Or.inl (by dsimp [z]; omega)
      exact hno z huz hzv
    · exact he
  · intro he
    refine ⟨(strictRelA_iff hn u v).mpr (Or.inr he), fun z huz hzv => ?_⟩
    have h1 : z.1.1 < u.1.1 := by
      rcases (strictRelA_iff hn u z).mp huz with h | ⟨h, _⟩ <;> omega
    have h2 : v.1.1 < z.1.1 := by
      rcases (strictRelA_iff hn z v).mp hzv with h | ⟨h, _⟩ <;> omega
    have := he.1
    omega

/-- Verification that Requirement 1 holds for every `A_n(x)` (`4 ≤ n`, `2 ≤ x ≤ n - 2`). -/
theorem satisfiesBranchingCondition_frameA {n x : ℕ} (hn : 4 ≤ n) :
    SatisfiesBranchingCondition (frameA n x) := by
  have hchain : ∀ u : (frameA n x).World, ∀ k : ℕ,
      HasStrictChain (frameA n x) u k ↔ k ≤ u.1.1 := by
    intro u k
    constructor
    · rintro ⟨c, hc0, hstep⟩
      have hdec : ∀ t ≤ k, (c t).1.1 + t ≤ u.1.1 := by
        intro t
        induction t with
        | zero => intro _; simp [hc0]
        | succ t ih =>
          intro htk
          have hprev := ih (by omega)
          have hlt : (c (t + 1)).1.1 < (c t).1.1 := by
            rcases (strictRelA_iff hn (c t) (c (t + 1))).mp (hstep t (by omega)) with h | ⟨h, _⟩ <;>
              omega
          omega
      have := hdec k le_rfl
      omega
    · intro hku
      have hbuild : ∀ m : ℕ, ∀ w : (frameA n x).World, m ≤ w.1.1 →
          HasStrictChain (frameA n x) w m := by
        intro m
        induction m with
        | zero => intro w _; exact ⟨fun _ => w, rfl, fun _ ht => by omega⟩
        | succ m ih =>
          intro w hmw
          have hw_le : w.1.1 ≤ n - 1 := worldA_fst_le hn w
          by_cases hw1 : w.1.1 = 1
          · let w' : (frameA n x).World := ⟨(0, 0), Or.inl ⟨rfl, by omega⟩⟩
            have hww' : StrictRel (frameA n x) w w' :=
              (strictRelA_iff hn w w').mpr (Or.inr ⟨hw1, Or.inl rfl⟩)
            have hm0 : m = 0 := by omega
            subst hm0
            exact ⟨fun t => if t = 0 then w else w', rfl, fun t ht => by
              have : t = 0 := by omega
              subst this; exact hww'⟩
          · obtain ⟨t, htw, _⟩ := exists_fin4_ne_two w.1.2 0
            let w' : (frameA n x).World :=
              ⟨(w.1.1 - 1, t.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
            have hww' : StrictRel (frameA n x) w w' :=
              (strictRelA_iff hn w w').mpr (Or.inr ⟨by dsimp [w']; omega,
                Or.inr (Or.inr (Or.inr htw.symm))⟩)
            obtain ⟨c, hc0, hsc⟩ := ih w' (by dsimp [w']; omega)
            refine ⟨fun r => match r with | 0 => w | r + 1 => c r, rfl, fun r hr => ?_⟩
            cases r with
            | zero => simpa [hc0] using hww'
            | succ r => exact hsc r (by omega)
      exact hbuild k u hku
  have hdepth : ∀ (u : (frameA n x).World) (d : ℕ),
      HasDepth (frameA n x) u d ↔ d = u.1.1 + 1 := by
    intro u d
    unfold HasDepth
    rw [hchain u (d - 1), hchain u d]
    omega
  constructor
  · intro u hu
    have hu1 : u.1.1 = 1 := by have := (hdepth u 2).mp hu; omega
    let v0 : (frameA n x).World := ⟨(0, 0), Or.inl ⟨rfl, by omega⟩⟩
    let v1 : (frameA n x).World := ⟨(0, 1), Or.inl ⟨rfl, by omega⟩⟩
    have hv0 : Covers (frameA n x) u v0 := (coversA_iff hn u v0).mpr ⟨hu1, Or.inl rfl⟩
    have hv1 : Covers (frameA n x) u v1 := (coversA_iff hn u v1).mpr ⟨hu1, Or.inl rfl⟩
    let e : Bool ≃ {v : (frameA n x).World // Covers (frameA n x) u v} :=
      { toFun := fun b => if b then ⟨v1, hv1⟩ else ⟨v0, hv0⟩
        invFun := fun v => v.1.1.2 == 1
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun ⟨v, hv⟩ => by
          have he := (coversA_iff hn u v).mp hv
          have hv_fst : v.1.1 = 0 := by have := he.1; omega
          have hv_snd : v.1.2 ≤ 1 := by
            rcases v.2 with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          by_cases hs : v.1.2 = 0
          · have : v = v0 := Subtype.ext (Prod.ext hv_fst hs)
            subst this; rfl
          · have hs1 : v.1.2 = 1 := by omega
            have : v = v1 := Subtype.ext (Prod.ext hv_fst hs1)
            subst this; rfl }
    simpa [branchingDegree] using (Nat.card_congr e.symm)
  · intro u d hud hd2
    have hu2 : 2 ≤ u.1.1 := by have := (hdepth u d).mp hud; omega
    have hu_le : u.1.1 ≤ n - 1 := worldA_fst_le hn u
    let mkNode : Fin 4 → (frameA n x).World := fun t =>
      ⟨(u.1.1 - 1, t.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    obtain ⟨t₁, ht₁, _⟩ := exists_fin4_ne_two u.1.2 u.1.2
    obtain ⟨t₂, ht₂, h12⟩ := exists_fin4_ne_two u.1.2 t₁.1
    have ht₃_ex : ∃ t₃ : Fin 4, t₃.1 ≠ u.1.2 ∧ t₃.1 ≠ t₁.1 ∧ t₃.1 ≠ t₂.1 := by
      by_contra h
      push Not at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      omega
    obtain ⟨t₃, ht₃, h13, h23⟩ := ht₃_ex
    have hcov : ∀ t : Fin 4, t.1 ≠ u.1.2 → Covers (frameA n x) u (mkNode t) := fun t hne =>
      (coversA_iff hn u (mkNode t)).mpr
        ⟨by dsimp [mkNode]; omega, Or.inr (Or.inr (Or.inr hne.symm))⟩
    let f : Fin 3 → {v : (frameA n x).World // Covers (frameA n x) u v}
      | 0 => ⟨mkNode t₁, hcov t₁ ht₁⟩
      | 1 => ⟨mkNode t₂, hcov t₂ ht₂⟩
      | 2 => ⟨mkNode t₃, hcov t₃ ht₃⟩
    have hfin : Finite {v : (frameA n x).World // Covers (frameA n x) u v} := by
      let g : {v : (frameA n x).World // Covers (frameA n x) u v} → Fin 4 := fun ⟨v, hv⟩ =>
        ⟨v.1.2, by
          have hv1 : v.1.1 = u.1.1 - 1 := by have := ((coversA_iff hn u v).mp hv).1; omega
          rcases v.2 with ⟨ha, _⟩ | ⟨_, _, h3⟩ | ⟨ha, _⟩ <;> omega⟩
      refine Finite.of_injective g fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hgeq => ?_
      have h1 : v₁.1.1 = u.1.1 - 1 := by have := ((coversA_iff hn u v₁).mp hv₁).1; omega
      have h2 : v₂.1.1 = u.1.1 - 1 := by have := ((coversA_iff hn u v₂).mp hv₂).1; omega
      exact Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) (congrArg Fin.val hgeq)))
    have hinj : Function.Injective f := by
      intro a b hab
      have hsnd : (f a).1.1.2 = (f b).1.1.2 := congrArg (fun q => q.1.1.2) hab
      fin_cases a <;> fin_cases b <;> dsimp [f, mkNode] at hsnd <;> omega
    simpa [branchingDegree] using Nat.card_le_card_of_injective f hinj

theorem worldC_fst_le {n s : ℕ} (hn : 4 ≤ n) (hs2 : s ≤ n - 2) (u : WorldC n s) :
    u.1.1 ≤ n - 1 := by
  rcases u.2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem relC_two_step {n s : ℕ} (hn : 4 ≤ n) (hs2 : s ≤ n - 2) :
    ∀ (d : ℕ) (u v : WorldC n s), 2 ≤ d → u.1.1 = v.1.1 + d →
      (frameC n s).rel u v := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ d ih =>
    intro u v hd huv
    have hu_le : u.1.1 ≤ n - 1 := worldC_fst_le hn hs2 u
    by_cases hd2 : d = 1
    · subst hd2
      by_cases hms : v.1.1 + 1 = s
      · let z : WorldC n s := ⟨(s, 0), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        have huz : EdgeC n s u z := ⟨by dsimp [z]; omega, Or.inr (Or.inl rfl)⟩
        have hzv : EdgeC n s z v := ⟨by dsimp [z]; omega, Or.inr (Or.inr (Or.inl rfl))⟩
        exact (Relation.ReflTransGen.single huz).tail hzv
      · obtain ⟨t, htu, htv⟩ := exists_fin4_ne_two u.1.2 v.1.2
        let z : WorldC n s :=
          ⟨(v.1.1 + 1, t.1), Or.inr (Or.inl ⟨by omega, by omega, hms, by omega⟩)⟩
        have huz : EdgeC n s u z :=
          ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr htu.symm)))⟩
        have hzv : EdgeC n s z v :=
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr htv)))⟩
        exact (Relation.ReflTransGen.single huz).tail hzv
    · have hd' : 2 ≤ d := by omega
      by_cases hms : v.1.1 + d = s
      · let z : WorldC n s := ⟨(s, 0), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        have huz : EdgeC n s u z := ⟨by dsimp [z]; omega, Or.inr (Or.inl rfl)⟩
        exact (Relation.ReflTransGen.single huz).trans (ih z v hd' (by dsimp [z]; omega))
      · obtain ⟨t, htu, _⟩ := exists_fin4_ne_two u.1.2 0
        let z : WorldC n s :=
          ⟨(v.1.1 + d, t.1), Or.inr (Or.inl ⟨by omega, by omega, hms, by omega⟩)⟩
        have huz : EdgeC n s u z :=
          ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr htu.symm)))⟩
        exact (Relation.ReflTransGen.single huz).trans (ih z v hd' rfl)

theorem relC_iff {n s : ℕ} (hn : 4 ≤ n) (hs2 : s ≤ n - 2) (u v : WorldC n s) :
    (frameC n s).rel u v ↔ u = v ∨ v.1.1 + 2 ≤ u.1.1 ∨ EdgeC n s u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      have hstep : b.1.1 = c.1.1 + 1 := hbc.1
      rcases ih with rfl | h2 | hab
      · exact Or.inr (Or.inr hbc)
      · exact Or.inr (Or.inl (by omega))
      · have : u.1.1 = b.1.1 + 1 := hab.1
        exact Or.inr (Or.inl (by omega))
  · rintro (rfl | h2 | hedge)
    · exact Relation.ReflTransGen.refl
    · exact relC_two_step hn hs2 (u.1.1 - v.1.1) u v (by omega) (by omega)
    · exact Relation.ReflTransGen.single hedge

theorem relC_fst_lt_of_ne {n s : ℕ} (hn : 4 ≤ n) (hs2 : s ≤ n - 2) {u v : WorldC n s}
    (h : (frameC n s).rel u v) (hne : u ≠ v) : v.1.1 < u.1.1 := by
  rw [relC_iff hn hs2] at h
  rcases h with rfl | h2 | ⟨h1, _⟩
  · exact absurd rfl hne
  · omega
  · omega

/-! ### Part 1: `sepFormula` fails on every `frameA n x` (`4 ≤ n`, `2 ≤ x ≤ n - 2`) -/

def valA (n x : ℕ) (idx : Fin 8) (w : (frameA n x).World) : Prop :=
  if idx.1 < 4 then
    w.1.1 < x - 1 ∨ (w.1.1 = x - 1 ∧ w.1.2 ≠ idx.1)
  else
    w.1.1 < x ∨ (w.1.1 = x ∧ w.1.2 ≠ idx.1 - 4)

theorem valA_pIdx {n x : ℕ} (k : Fin 4) (w : (frameA n x).World) :
    valA n x (pIdx k) w ↔ w.1.1 < x - 1 ∨ (w.1.1 = x - 1 ∧ w.1.2 ≠ k.1) := by
  have hk : k.1 < 4 := k.2
  simp [valA, pIdx, hk]

theorem valA_qIdx {n x : ℕ} (l : Fin 4) (w : (frameA n x).World) :
    valA n x (qIdx l) w ↔ w.1.1 < x ∨ (w.1.1 = x ∧ w.1.2 ≠ l.1) := by
  have hl : ¬ l.1 + 4 < 4 := by omega
  simp [valA, qIdx, hl]

theorem isHereditary_valA {n x : ℕ} (hn : 4 ≤ n) : IsHereditary (frameA n x) (valA n x) := by
  intro idx u v huv hu
  by_cases heq : u = v
  · subst heq; exact hu
  · have hlt : v.1.1 < u.1.1 := relA_fst_lt_of_ne hn huv heq
    unfold valA at hu ⊢
    split_ifs at hu ⊢
    · rcases hu with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)
    · rcases hu with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)

theorem valA_formP_iff {n x : ℕ} (k : Fin 4) (w : (frameA n x).World) :
    Forces (frameA n x) (valA n x) w (formP k) ↔
      w.1.1 < x - 1 ∨ (w.1.1 = x - 1 ∧ w.1.2 = k.1) := by
  rw [forces_formP]
  constructor
  · intro h
    obtain ⟨r₁, hr₁⟩ := exists_fin4_ne k
    rcases (valA_pIdx r₁ w).mp (h r₁ hr₁) with hlt | ⟨heq, _⟩
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hw3 : w.1.2 ≤ 3 := by
        rcases w.2 with ⟨_, h1⟩ | ⟨_, _, h3⟩ | ⟨_, h0⟩ <;> omega
      by_contra hne
      let r : Fin 4 := ⟨w.1.2, by omega⟩
      have hrk : r ≠ k := fun hr => hne (congrArg Fin.val hr)
      rcases (valA_pIdx r w).mp (h r hrk) with hlt | ⟨_, hbad⟩
      · omega
      · exact hbad rfl
  · intro hw r hrk
    rw [valA_pIdx]
    rcases hw with hlt | ⟨heq, hsnd⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun hs => hrk (Fin.ext (hs.symm.trans hsnd))⟩

theorem valA_formQ_iff {n x : ℕ} (l : Fin 4) (w : (frameA n x).World) :
    Forces (frameA n x) (valA n x) w (formQ l) ↔
      w.1.1 < x ∨ (w.1.1 = x ∧ w.1.2 = l.1) := by
  rw [forces_formQ]
  constructor
  · intro h
    obtain ⟨r₁, hr₁⟩ := exists_fin4_ne l
    rcases (valA_qIdx r₁ w).mp (h r₁ hr₁) with hlt | ⟨heq, _⟩
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hw3 : w.1.2 ≤ 3 := by
        rcases w.2 with ⟨_, h1⟩ | ⟨_, _, h3⟩ | ⟨_, h0⟩ <;> omega
      by_contra hne
      let r : Fin 4 := ⟨w.1.2, by omega⟩
      have hrl : r ≠ l := fun hr => hne (congrArg Fin.val hr)
      rcases (valA_qIdx r w).mp (h r hrl) with hlt | ⟨_, hbad⟩
      · omega
      · exact hbad rfl
  · intro hw r hrl
    rw [valA_qIdx]
    rcases hw with hlt | ⟨heq, hsnd⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun hs => hrl (Fin.ext (hs.symm.trans hsnd))⟩

theorem valA_formB_iff {n x : ℕ} (w : (frameA n x).World) :
    Forces (frameA n x) (valA n x) w formB ↔ w.1.1 < x := by
  rw [forces_formB]
  constructor
  · intro h
    rcases (valA_qIdx 0 w).mp (h 0) with hlt | ⟨heq, _⟩
    · exact hlt
    · exfalso
      have hw3 : w.1.2 ≤ 3 := by
        rcases w.2 with ⟨_, h1⟩ | ⟨_, _, h3⟩ | ⟨_, h0⟩ <;> omega
      let r : Fin 4 := ⟨w.1.2, by omega⟩
      rcases (valA_qIdx r w).mp (h r) with hlt | ⟨_, hbad⟩
      · omega
      · exact hbad rfl
  · intro hlt r
    exact (valA_qIdx r w).mpr (Or.inl hlt)

theorem valA_formUnionP_iff {n x : ℕ} (hx1 : 2 ≤ x) (w : (frameA n x).World) :
    Forces (frameA n x) (valA n x) w formUnionP ↔ w.1.1 < x := by
  rw [forces_formUnionP]
  constructor
  · rintro ⟨k, hk⟩
    rcases (valA_formP_iff k w).mp hk with hlt | ⟨heq, _⟩ <;> omega
  · intro hlt
    by_cases hlt' : w.1.1 < x - 1
    · exact ⟨0, (valA_formP_iff 0 w).mpr (Or.inl hlt')⟩
    · have heq : w.1.1 = x - 1 := by omega
      have hw3 : w.1.2 ≤ 3 := by
        rcases w.2 with ⟨_, h1⟩ | ⟨_, _, h3⟩ | ⟨_, h0⟩ <;> omega
      let k : Fin 4 := ⟨w.1.2, by omega⟩
      exact ⟨k, (valA_formP_iff k w).mpr (Or.inr ⟨heq, rfl⟩)⟩

theorem not_valid_frameA {n x : ℕ} (hn : 4 ≤ n) (hx1 : 2 ≤ x) (hx2 : x ≤ n - 2) :
    ¬ Valid (frameA n x) sepFormula := by
  intro hval
  let root : (frameA n x).World := ⟨(n - 1, 0), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hroot := hval (valA n x) (isHereditary_valA hn) root
  have hG2 : Forces (frameA n x) (valA n x) root formG2 := by
    rw [forces_formG2]
    intro l k u _ hu v huv hvQ
    rcases (valA_formQ_iff l v).mp hvQ with hlt | ⟨hvx, _⟩
    · exact (valA_qIdx l v).mpr (Or.inl hlt)
    · exfalso
      let topK : (frameA n x).World :=
        ⟨(x - 1, k.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      have hedge : EdgeA n x v topK := ⟨by dsimp [topK]; omega, Or.inr (Or.inl hvx)⟩
      have halpha : Forces (frameA n x) (valA n x) v (formAlpha k) := hu v huv hvQ
      have htopP : Forces (frameA n x) (valA n x) topK (formP k) :=
        (valA_formP_iff k topK).mpr (Or.inr ⟨rfl, rfl⟩)
      have htop_p : valA n x (pIdx k) topK :=
        halpha topK (Relation.ReflTransGen.single hedge) htopP
      rcases (valA_pIdx k topK).mp htop_p with hlt | ⟨_, hne⟩
      · dsimp [topK] at hlt; omega
      · exact hne rfl
  have hG3 : Forces (frameA n x) (valA n x) root formG3 := fun v _ hv =>
    (valA_formUnionP_iff hx1 v).mpr ((valA_formB_iff v).mp hv)
  have hG4 : Forces (frameA n x) (valA n x) root formG4 := fun v _ hv =>
    (valA_formB_iff v).mpr ((valA_formUnionP_iff hx1 v).mp hv)
  have hor := hroot root Relation.ReflTransGen.refl ⟨hG2, hG3, hG4⟩
  rw [forces_bigOr] at hor
  obtain ⟨_, hmem, hbeta⟩ := hor
  simp only [List.mem_map] at hmem
  obtain ⟨l, _, rfl⟩ := hmem
  let wl : (frameA n x).World := ⟨(x, l.1), Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  have hrw : (frameA n x).rel root wl := by
    rw [relA_iff hn]
    by_cases hxn : x = n - 2
    · exact Or.inr (Or.inr ⟨by dsimp [root, wl]; omega, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact Or.inr (Or.inl (by dsimp [root, wl]; omega))
  have hwlQ : Forces (frameA n x) (valA n x) wl (formQ l) :=
    (valA_formQ_iff l wl).mpr (Or.inr ⟨rfl, rfl⟩)
  rcases (valA_qIdx l wl).mp (hbeta wl hrw hwlQ) with hlt | ⟨_, hne⟩
  · dsimp [wl] at hlt; omega
  · exact hne rfl

/-! ### Part 2: `sepFormula` is valid on every `frameC n s` (`4 ≤ n`, `1 ≤ s ≤ n - 2`) -/

theorem exists_min_witnessC {n s : ℕ} (hn : 4 ≤ n) (hs2 : s ≤ n - 2)
    {V : Fin 8 → (frameC n s).World → Prop} (hV : IsHereditary (frameC n s) V)
    {r : (frameC n s).World} {l : Fin 4} (hnb : ¬ Forces (frameC n s) V r (formBeta l)) :
    ∃ w : (frameC n s).World,
      (frameC n s).rel r w ∧
      Forces (frameC n s) V w (formQ l) ∧
      ¬ V (qIdx l) w ∧
      ∀ v : (frameC n s).World,
        (frameC n s).rel w v → w ≠ v → Forces (frameC n s) V v formB := by
  classical
  have hex : ∃ i : ℕ, ∃ w : (frameC n s).World,
      w.1.1 = i ∧ (frameC n s).rel r w ∧ Forces (frameC n s) V w (formQ l) ∧ ¬ V (qIdx l) w := by
    simp only [formBeta, Forces, not_forall] at hnb
    obtain ⟨w, hrw, hwQ, hnw⟩ := hnb
    exact ⟨w.1.1, w, rfl, hrw, hwQ, hnw⟩
  obtain ⟨w, hwi, hrw, hwQ, hnw⟩ := Nat.find_spec hex
  refine ⟨w, hrw, hwQ, hnw, ?_⟩
  intro v hwv hne
  have hlt : v.1.1 < Nat.find hex := by
    rw [← hwi]
    exact relC_fst_lt_of_ne hn hs2 hwv hne
  have hvQ : Forces (frameC n s) V v (formQ l) := forces_mono (frameC n s) hV (formQ l) hwv hwQ
  have hvq : V (qIdx l) v := by
    by_contra hnv
    exact Nat.find_min hex hlt ⟨v, rfl, Relation.ReflTransGen.trans hrw hwv, hvQ, hnv⟩
  rw [forces_formB]
  intro r'
  by_cases hrl : r' = l
  · subst hrl; exact hvq
  · exact (forces_formQ (frameC n s) V v l).mp hvQ r' hrl

theorem valid_frameC {n s : ℕ} (hn : 4 ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2) :
    Valid (frameC n s) sepFormula := by
  intro V hV _ r _ ⟨hG2, hG3, hG4⟩
  by_contra hnor
  have hnb : ∀ l : Fin 4, ¬ Forces (frameC n s) V r (formBeta l) := fun l hl =>
    hnor ((forces_bigOr (frameC n s) V r _).mpr
      ⟨formBeta l, List.mem_map.mpr ⟨l, mem_fin4List l, rfl⟩, hl⟩)
  choose w hrw hwQ hnwq hwstrict using fun l => exists_min_witnessC hn hs2 hV (hnb l)
  have hw_anti : ∀ {l₁ l₂ : Fin 4}, l₁ ≠ l₂ → ¬ (frameC n s).rel (w l₁) (w l₂) := by
    intro l₁ l₂ hne hrel
    exact hnwq l₂ (hV (qIdx l₂) hrel
      ((forces_formQ (frameC n s) V (w l₁) l₁).mp (hwQ l₁) l₂ hne.symm))
  have hw_ne : ∀ {l₁ l₂ : Fin 4}, l₁ ≠ l₂ → w l₁ ≠ w l₂ :=
    fun hne heq => hw_anti hne (heq ▸ Relation.ReflTransGen.refl)
  have hu_ex : ∀ l k : Fin 4, ∃ u : (frameC n s).World,
      (frameC n s).rel (w l) u ∧ w l ≠ u ∧
      Forces (frameC n s) V u (formP k) ∧ ¬ V (pIdx k) u := by
    intro l k
    have hg2 := (forces_formG2 (frameC n s) V r).mp hG2 l k
    have hwl_nb : ¬ Forces (frameC n s) V (w l) (formBeta l) := fun hb =>
      hnwq l (hb (w l) Relation.ReflTransGen.refl (hwQ l))
    have hwl_nqa : ¬ Forces (frameC n s) V (w l) (.imp (formQ l) (formAlpha k)) := fun hqa =>
      hwl_nb (hg2 (w l) (hrw l) hqa)
    simp only [Forces, formAlpha, not_forall] at hwl_nqa
    obtain ⟨z, hwz, _, u, hzu, huP, hnup⟩ := hwl_nqa
    have hwu : (frameC n s).rel (w l) u := Relation.ReflTransGen.trans hwz hzu
    have hne : w l ≠ u := by
      intro heq
      subst heq
      have huU : Forces (frameC n s) V (w l) formUnionP :=
        (forces_formUnionP (frameC n s) V (w l)).mpr ⟨k, huP⟩
      exact hnwq l ((forces_formB (frameC n s) V (w l)).mp (hG4 (w l) (hrw l) huU) l)
    exact ⟨u, hwu, hne, huP, hnup⟩
  choose u hwu hwu_ne huP hnup using hu_ex
  have hu_ne : ∀ {l : Fin 4} {k₁ k₂ : Fin 4}, k₁ ≠ k₂ → u l k₁ ≠ u l k₂ := by
    intro l k₁ k₂ hne heq
    have hp : V (pIdx k₂) (u l k₁) :=
      (forces_formP (frameC n s) V (u l k₁) k₁).mp (huP l k₁) k₂ hne.symm
    exact hnup l k₂ (heq ▸ hp)
  obtain ⟨l₀, _, hl₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 4)) (fun l => (w l).1.1)
      Finset.univ_nonempty
  have hmin : ∀ l : Fin 4, (w l₀).1.1 ≤ (w l).1.1 := fun l => hl₀_min l (Finset.mem_univ l)
  set iw := (w l₀).1.1
  have hmax : ∀ l : Fin 4, (w l).1.1 ≤ iw + 1 := by
    intro l
    by_contra hgt
    have hne : l ≠ l₀ := fun he => by subst he; omega
    exact hw_anti hne ((relC_iff hn hs2 (w l) (w l₀)).mpr (Or.inr (Or.inl (by omega))))
  have hiw_pos : 0 < iw := by
    have := relC_fst_lt_of_ne hn hs2 (hwu l₀ 0) (hwu_ne l₀ 0); omega
  have hiw_ge2 : 2 ≤ iw := by
    by_contra hlt2
    have hu0 : ∀ k : Fin 4, (u l₀ k).1.1 = 0 := fun k => by
      have := relC_fst_lt_of_ne hn hs2 (hwu l₀ k) (hwu_ne l₀ k); omega
    have husnd : ∀ k : Fin 4, (u l₀ k).1.2 ≤ 1 := fun k => by
      have := hu0 k
      rcases (u l₀ k).2 with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    obtain ⟨k₁, k₂, hne, hsnd⟩ := not_inj_fin4_le_one husnd
    exact hu_ne hne (Subtype.ext (Prod.ext ((hu0 k₁).trans (hu0 k₂).symm) hsnd))
  have hiw_le : iw ≤ n - 2 := by
    have := worldC_fst_le hn hs2 (w l₀)
    by_contra hgt
    have hall : ∀ l : Fin 4, (w l).1 = (n - 1, 0) := fun l => by
      have h1 : (w l).1.1 = n - 1 := by
        have := hmin l; have := worldC_fst_le hn hs2 (w l); omega
      have h2 : (w l).1.2 = 0 := by
        rcases (w l).2 with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
      exact Prod.ext h1 h2
    exact hw_ne fin4_0_ne_1 (Subtype.ext ((hall 0).trans (hall 1).symm))
  have hiw_ne_s : iw ≠ s := by
    intro heqs
    obtain ⟨l₁, hl₁⟩ := exists_fin4_ne l₀
    have := hmin l₁; have := hmax l₁
    by_cases hsame : (w l₁).1.1 = s
    · have hs0 : ∀ l : Fin 4, (w l).1.1 = s → (w l).1.2 = 0 := fun l hl => by
        rcases (w l).2 with ⟨ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
      exact hw_ne hl₁ (Subtype.ext (Prod.ext (hsame.trans heqs.symm)
        ((hs0 l₁ hsame).trans (hs0 l₀ heqs).symm)))
    · exact hw_anti hl₁ (Relation.ReflTransGen.single ⟨by omega, Or.inr (Or.inl heqs)⟩)
  set m := iw - 1
  by_cases hms : m = s
  · let z : WorldC n s := ⟨(s, 0), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have hwz : (frameC n s).rel (w l₀) z :=
      Relation.ReflTransGen.single ⟨by dsimp [z]; omega, Or.inr (Or.inl rfl)⟩
    have hwz_ne : w l₀ ≠ z := fun he => by
      have : iw = s := congrArg (fun q : WorldC n s => q.1.1) he; omega
    have hzB : Forces (frameC n s) V z formB := hwstrict l₀ z hwz hwz_ne
    have hrz : (frameC n s).rel r z := Relation.ReflTransGen.trans (hrw l₀) hwz
    obtain ⟨k₀, hzk₀⟩ := (forces_formUnionP (frameC n s) V z).mp (hG3 z hrz hzB)
    obtain ⟨k₁, hk₁⟩ := exists_fin4_ne k₀
    have hzp : V (pIdx k₁) z := (forces_formP (frameC n s) V z k₀).mp hzk₀ k₁ hk₁
    have hult : (u l₀ k₁).1.1 ≤ s := by
      have := relC_fst_lt_of_ne hn hs2 (hwu l₀ k₁) (hwu_ne l₀ k₁); omega
    have hzu : (frameC n s).rel z (u l₀ k₁) := by
      refine (relC_iff hn hs2 z (u l₀ k₁)).mpr ?_
      by_cases heq : (u l₀ k₁).1.1 = s
      · left
        have hsnd : (u l₀ k₁).1.2 = 0 := by
          rcases (u l₀ k₁).2 with ⟨ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
        exact Subtype.ext (Prod.ext heq.symm hsnd.symm)
      · by_cases heq1 : (u l₀ k₁).1.1 + 1 = s
        · exact Or.inr (Or.inr ⟨by dsimp [z]; omega, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact Or.inr (Or.inl (by dsimp [z]; omega))
    exact hnup l₀ k₁ (hV (pIdx k₁) hzu hzp)
  · let z : Fin 4 → WorldC n s := fun t =>
      ⟨(m, t.1), Or.inr (Or.inl ⟨by omega, by omega, hms, by omega⟩)⟩
    have hz_seen : ∀ t : Fin 4, ∃ l : Fin 4, (frameC n s).rel (w l) (z t) ∧ w l ≠ z t := by
      intro t
      by_contra hnone
      push Not at hnone
      have hsame : ∀ l : Fin 4, (w l).1 = (iw, t.1) := fun l => by
        have := hmin l; have := hmax l
        have hne_z : w l ≠ z t := fun he => by
          have : (w l).1.1 = m := congrArg (fun q : WorldC n s => q.1.1) he; omega
        have hnrel : ¬ (frameC n s).rel (w l) (z t) := fun hrel => hne_z (hnone l hrel)
        have hfst : (w l).1.1 = iw := by
          by_contra hne_iw
          exact hnrel ((relC_iff hn hs2 (w l) (z t)).mpr (Or.inr (Or.inl (by dsimp [z]; omega))))
        have hsnd : (w l).1.2 = t.1 := by
          by_contra hne_t
          exact hnrel (Relation.ReflTransGen.single
            ⟨by dsimp [z]; omega, Or.inr (Or.inr (Or.inr (Or.inr hne_t)))⟩)
        exact Prod.ext hfst hsnd
      exact hw_ne fin4_0_ne_1 (Subtype.ext ((hsame 0).trans (hsame 1).symm))
    have hf_ex : ∀ t : Fin 4, ∃ k : Fin 4, Forces (frameC n s) V (z t) (formP k) := by
      intro t
      obtain ⟨l, hwlz, hne⟩ := hz_seen t
      exact (forces_formUnionP (frameC n s) V (z t)).mp
        (hG3 (z t) (Relation.ReflTransGen.trans (hrw l) hwlz) (hwstrict l (z t) hwlz hne))
    choose f hf using hf_ex
    have hz_to_below : ∀ (v : WorldC n s) (t : Fin 4),
        v.1.1 < m → t.1 ≠ v.1.2 → (frameC n s).rel (z t) v := by
      intro v t hlt hne
      refine (relC_iff hn hs2 (z t) v).mpr ?_
      by_cases h1 : m = v.1.1 + 1
      · exact Or.inr (Or.inr ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr hne)))⟩)
      · exact Or.inr (Or.inl (by dsimp [z]; omega))
    have hex_below : ∃ kStar : Fin 4, (u l₀ kStar).1.1 < m := by
      by_contra hnone
      push Not at hnone
      have hum : ∀ k : Fin 4, (u l₀ k).1.1 = m := fun k => by
        have := relC_fst_lt_of_ne hn hs2 (hwu l₀ k) (hwu_ne l₀ k)
        have := hnone k; omega
      have husnd3 : ∀ k : Fin 4, (u l₀ k).1.2 ≤ 3 := fun k => by
        have := hum k
        rcases (u l₀ k).2 with ⟨ha, _⟩ | ⟨_, _, _, h3⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      have hwsnd3 : (w l₀).1.2 ≤ 3 := by
        rcases (w l₀).2 with ⟨ha, _⟩ | ⟨_, _, _, h3⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      have havoid : ∀ k : Fin 4, (⟨(u l₀ k).1.2, by have := husnd3 k; omega⟩ : Fin 4) ≠
          ⟨(w l₀).1.2, by omega⟩ := by
        intro k heq
        have hsnd_eq : (u l₀ k).1.2 = (w l₀).1.2 := congrArg Fin.val heq
        have hkm := hum k
        rcases (relC_iff hn hs2 (w l₀) (u l₀ k)).mp (hwu l₀ k) with hsame | h2 | ⟨_, hdisj⟩
        · exact hwu_ne l₀ k hsame
        · omega
        · rcases hdisj with h0 | hs' | hs'' | hn1 | hne <;> omega
      obtain ⟨k₁, k₂, hne, hfeq⟩ := not_inj_fin4_avoid havoid
      exact hu_ne hne
        (Subtype.ext (Prod.ext ((hum k₁).trans (hum k₂).symm) (congrArg Fin.val hfeq)))
    obtain ⟨kStar, hkStar⟩ := hex_below
    set b := (u l₀ kStar).1.2
    have hf_eq : ∀ t : Fin 4, t.1 ≠ b → f t = kStar := by
      intro t htb
      by_contra hfk
      have hp : V (pIdx kStar) (z t) :=
        (forces_formP (frameC n s) V (z t) (f t)).mp (hf t) kStar (Ne.symm hfk)
      exact hnup l₀ kStar (hV (pIdx kStar) (hz_to_below (u l₀ kStar) t hkStar htb) hp)
    have hforced : ∀ k' : Fin 4, k' ≠ kStar → (u l₀ k').1 = (m, b) := by
      intro k' hk'
      have hle_m : (u l₀ k').1.1 ≤ m := by
        have := relC_fst_lt_of_ne hn hs2 (hwu l₀ k') (hwu_ne l₀ k'); omega
      by_cases hlt_m : (u l₀ k').1.1 < m
      · exfalso
        obtain ⟨t, htb, htu⟩ := exists_fin4_ne_two b (u l₀ k').1.2
        have hft : f t = kStar := hf_eq t htb
        have hp : V (pIdx k') (z t) :=
          (forces_formP (frameC n s) V (z t) kStar).mp (hft ▸ hf t) k' hk'
        exact hnup l₀ k' (hV (pIdx k') (hz_to_below (u l₀ k') t hlt_m htu) hp)
      · have heq_m : (u l₀ k').1.1 = m := by omega
        have hsnd3 : (u l₀ k').1.2 ≤ 3 := by
          rcases (u l₀ k').2 with ⟨ha, _⟩ | ⟨_, _, _, h3⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
        let t : Fin 4 := ⟨(u l₀ k').1.2, by omega⟩
        have huz : u l₀ k' = z t := Subtype.ext (Prod.ext heq_m rfl)
        have htb : (u l₀ k').1.2 = b := by
          by_contra hne_b
          have hft : f t = kStar := hf_eq t hne_b
          have hp : V (pIdx k') (z t) :=
            (forces_formP (frameC n s) V (z t) kStar).mp (hft ▸ hf t) k' hk'
          exact hnup l₀ k' (huz ▸ hp)
        exact Prod.ext heq_m htb
    obtain ⟨k₁, k₂, hk₁, hk₂, h12⟩ := exists_two_fin4_ne kStar
    exact hu_ne h12 (Subtype.ext ((hforced k₁ hk₁).trans (hforced k₂ hk₂).symm))

end Mo449594Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449594.main) := by
  rintro ⟨_, hreq2⟩
  obtain ⟨N, hN⟩ := hreq2 8 Mo449594Disproof.sepFormula
  have hn4 : 4 ≤ max N 4 := le_max_right N 4
  obtain ⟨s, hs1, hs2, hns⟩ :=
    hN (max N 4) (le_max_left N 4)
      (fun _ hx1 hx2 => Mo449594Disproof.not_valid_frameA hn4 hx1 hx2)
  exact hns (Mo449594Disproof.valid_frameC hn4 hs1 hs2)
