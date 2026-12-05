import OMAStatements.S_mo_136648
import Mathlib

open OMA.S_mo_136648

namespace Aux136648

theorem iso_edist_le {V : Type*} {G H : SimpleGraph V} (e : G ≃g H) (u v : V) :
    H.edist (e u) (e v) ≤ G.edist u v := by
  rw [SimpleGraph.edist_eq_sInf (G := G)]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  have := SimpleGraph.edist_le (p.map e.toHom)
  simpa using this

theorem iso_edist {V : Type*} {G H : SimpleGraph V} (e : G ≃g H) (u v : V) :
    H.edist (e u) (e v) = G.edist u v := by
  refine le_antisymm (iso_edist_le e u v) ?_
  have := iso_edist_le e.symm (e u) (e v)
  simpa using this

theorem iso_dist {V : Type*} {G H : SimpleGraph V} (e : G ≃g H) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  unfold SimpleGraph.dist
  rw [iso_edist]

theorem iso_diam {V : Type*} {G H : SimpleGraph V} (e : G ≃g H) : H.diam = G.diam := by
  unfold SimpleGraph.diam
  congr 1
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist]
  rw [← e.toEquiv.iSup_comp]
  refine iSup_congr fun u => ?_
  rw [← e.toEquiv.iSup_comp]
  exact iSup_congr fun v => iso_edist e u v

theorem ncard_pre {α β : Type*} (e : α ≃ β) (s : Set β) : (e ⁻¹' s).ncard = s.ncard :=
  Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])

variable {k : ℕ} {d : Fin k → ℕ}

def pull (σ : Equiv.Perm (Vertex d)) (G : Graph d) : Graph d := G.comap σ

theorem pull_adj (σ : Equiv.Perm (Vertex d)) (G : Graph d) (u v : Vertex d) :
    (pull σ G).Adj u v ↔ G.Adj (σ u) (σ v) := Iff.rfl

def pullIso (σ : Equiv.Perm (Vertex d)) (G : Graph d) : pull σ G ≃g G :=
  { toEquiv := σ, map_rel_iff' := Iff.rfl }

theorem pull_one (G : Graph d) : pull 1 G = G := by
  ext u v; rfl

theorem pull_mul (σ τ : Equiv.Perm (Vertex d)) (G : Graph d) :
    pull (σ * τ) G = pull τ (pull σ G) := by
  ext u v; rfl

theorem pull_dist (σ : Equiv.Perm (Vertex d)) (G : Graph d) (u v : Vertex d) :
    (pull σ G).dist u v = G.dist (σ u) (σ v) :=
  (iso_dist (pullIso σ G) u v).symm

theorem cond_iso {trees : Bool} {cap : Option ℕ} {G H : Graph d} (e : G ≃g H)
    (h : graphConditions trees cap G) : graphConditions trees cap H := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨e.connected_iff.mp h1, (iso_diam e).trans h2, fun ht => e.isTree_iff.mp (h3 ht), ?_⟩
  intro c hc v
  have h5 := h4 c hc (e.symm v)
  have h6 := e.image_neighborSet (v := e.symm v)
  rw [e.apply_symm_apply] at h6
  rw [← h6, Set.ncard_image_of_injective _ e.injective]
  exact h5

theorem profile_iso {G H : Graph d} (e : G ≃g H) (r : Vertex d) :
    profile d H (e r) ↔ profile d G r := by
  unfold profile
  refine forall_congr' fun i => ?_
  have : {v : Vertex d | G.dist r v = i.val + 1} = e.toEquiv ⁻¹' {v | H.dist (e r) v = i.val + 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← iso_dist e r v]
    rfl
  rw [this, ncard_pre]

theorem level_eq_zero {v : Vertex d} : level v = 0 ↔ v = root d := by
  rcases v with u | p <;> simp [level, root]

theorem ncard_level (i : Fin k) : {v : Vertex d | level v = i.val + 1}.ncard = d i := by
  have : {v : Vertex d | level v = i.val + 1}
      = (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) '' Set.univ := by
    ext v
    rcases v with u | ⟨i', j⟩
    · simp [level]
    · simp only [level, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, add_left_inj]
      constructor
      · intro h
        have : i' = i := Fin.ext h
        subst this
        exact ⟨j, rfl⟩
      · rintro ⟨j', h⟩
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
        rw [← h.1]
  rw [this, Set.ncard_image_of_injective _ (fun a b h => by simpa using h), Set.ncard_univ,
    Nat.card_fin]

theorem fl_walk {G : Graph d} (h : fixedLayers d G) :
    ∀ n (v : Vertex d), level v = n → ∃ p : G.Walk v (root d), p.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [level_eq_zero] at hv
    subst hv
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hne : v ≠ root d := by
      rintro rfl
      simp [level, root] at hv
    obtain ⟨u, hadj, hu⟩ := h.2 v hne
    obtain ⟨p, hp⟩ := ih u (by omega)
    exact ⟨.cons hadj p, by simp [hp]⟩

theorem fl_le {G : Graph d} (h : fixedLayers d G) {u v : Vertex d} (p : G.Walk u v) :
    level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := h.1 _ _ hadj.symm
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem fl_dist {G : Graph d} (h : fixedLayers d G) (v : Vertex d) :
    G.dist (root d) v = level v := by
  obtain ⟨p, hp⟩ := fl_walk h _ v rfl
  have hr : G.Reachable (root d) v := ⟨p.reverse⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have h1 := fl_le h q
  have h2 := SimpleGraph.dist_le p.reverse
  rw [SimpleGraph.Walk.length_reverse] at h2
  have h0 : level (root d) = 0 := rfl
  omega

theorem fl_of_dist {G : Graph d} (hc : G.Connected) (h : ∀ v, G.dist (root d) v = level v) :
    fixedLayers d G := by
  constructor
  · intro u v hadj
    rw [← h u, ← h v]
    have := hc.dist_triangle (u := root d) (v := v) (w := u)
    have h1 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    omega
  · intro v hv
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v (root d)
    cases p with
    | nil => exact absurd rfl hv
    | cons hadj q =>
      rename_i u
      refine ⟨u, hadj, ?_⟩
      have h1 := SimpleGraph.dist_le q
      rw [SimpleGraph.dist_comm] at h1 hp
      have h2 := hc.dist_triangle (u := root d) (v := u) (w := v)
      have h3 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      simp only [SimpleGraph.Walk.length_cons] at hp
      rw [h u] at h1 h2
      rw [h v] at hp h2
      omega

theorem fl_profile {G : Graph d} (h : fixedLayers d G) : profile d G (root d) := by
  intro i
  simp_rw [fl_dist h]
  exact ncard_level i

theorem fl_pull_iff {G : Graph d} (hc : G.Connected) (σ : Equiv.Perm (Vertex d)) :
    fixedLayers d (pull σ G) ↔ ∀ v, G.dist (σ (root d)) (σ v) = level v := by
  constructor
  · intro h v
    rw [← pull_dist, fl_dist h]
  · intro h
    refine fl_of_dist ((pullIso σ G).connected_iff.mpr hc) fun v => ?_
    rw [pull_dist, h]


theorem exists_perm {G : Graph d} {r : Vertex d} (h : profile d G r) :
    ∃ σ : Equiv.Perm (Vertex d), ∀ v, G.dist r (σ v) = level v := by
  classical
  have e : ∀ i : Fin k, Fin (d i) ≃ {v : Vertex d // G.dist r v = i.val + 1} := fun i =>
    (Finite.equivFinOfCardEq (by rw [← h i]; exact (Nat.card_coe_set_eq _))).symm
  let f : Vertex d → Vertex d := fun v => match v with
    | .inl _ => r
    | .inr p => (e p.1 p.2 : Vertex d)
  have hf : ∀ v, G.dist r (f v) = level v := by
    rintro (u | ⟨i, j⟩)
    · simp [f, level]
    · exact (e i j).2
  have hinj : Function.Injective f := by
    intro a b hab
    have hl : level a = level b := by rw [← hf a, ← hf b, hab]
    rcases a with u | ⟨i, j⟩ <;> rcases b with u' | ⟨i', j'⟩
    · rfl
    · simp [level] at hl
    · simp [level] at hl
    · simp only [level, add_left_inj] at hl
      have : i = i' := Fin.ext hl
      subst this
      simp only [f] at hab
      have := (e i).injective (Subtype.ext hab)
      rw [this]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

theorem level_lt (v : Vertex d) : level v < k + 1 := by
  rcases v with u | p
  · simp [level]
  · simp [level]

def lev (v : Vertex d) : Fin (k + 1) := ⟨level v, level_lt v⟩

theorem ncard_level_perms :
    {τ : Equiv.Perm (Vertex d) | ∀ v, level (τ v) = level v}.ncard = ∏ i, (d i).factorial := by
  have h1 : {τ : Equiv.Perm (Vertex d) | ∀ v, level (τ v) = level v}
      = {τ : Equiv.Perm (Vertex d) | (lev (d := d)) ∘ τ = lev} := by
    ext τ
    simp [funext_iff, lev, Fin.ext_iff]
  rw [h1, DomMulAct.stabilizer_ncard, Fin.prod_univ_succ]
  have h0 : {a : Vertex d | lev a = 0} = {root d} := by
    ext a
    simp [lev, Fin.ext_iff, level_eq_zero]
  have hs : ∀ i : Fin k, {a : Vertex d | lev a = i.succ} = {v | level v = i.val + 1} := by
    intro i
    ext a
    simp [lev, Fin.ext_iff]
  simp [h0, hs, ncard_level]

theorem ncard_A (G : Graph d) (r : Vertex d) [Decidable (profile d G r)] :
    {σ : Equiv.Perm (Vertex d) | ∀ v, G.dist r (σ v) = level v}.ncard
      = if profile d G r then ∏ i, (d i).factorial else 0 := by
  split_ifs with hp
  · obtain ⟨σ0, h0⟩ := exists_perm hp
    rw [← ncard_level_perms]
    have : {σ : Equiv.Perm (Vertex d) | ∀ v, G.dist r (σ v) = level v}
        = (fun τ => σ0 * τ) '' {τ : Equiv.Perm (Vertex d) | ∀ v, level (τ v) = level v} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hσ
        refine ⟨σ0⁻¹ * σ, fun v => ?_, by simp⟩
        have h2 : σ0 ((σ0⁻¹ * σ) v) = σ v := by simp
        rw [← h0, h2, hσ]
      · rintro ⟨τ, hτ, rfl⟩ v
        rw [Equiv.Perm.mul_apply, h0, hτ]
    rw [this, Set.ncard_image_of_injective _ (mul_right_injective σ0)]
  · have : {σ : Equiv.Perm (Vertex d) | ∀ v, G.dist r (σ v) = level v} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hσ
      apply hp
      intro i
      rw [← ncard_level (d := d) i, ← ncard_pre σ {v | G.dist r v = i.val + 1}]
      congr 1
      ext v
      simp [hσ]
    rw [this, Set.ncard_empty]

theorem ncard_setOf {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem count_T (rooted : Bool) {G : Graph d} (hc : G.Connected) (hp : profile d G (root d)) :
    {σ : Equiv.Perm (Vertex d) |
        (rooted = true → σ (root d) = root d) ∧ fixedLayers d (pull σ G)}.ncard
      = (∏ i, (d i).factorial) *
        (if rooted = true then 1 else {v : Vertex d | profile d G v}.ncard) := by
  classical
  have hroot : ∀ (σ : Equiv.Perm (Vertex d)) (r : Vertex d),
      (∀ v, G.dist r (σ v) = level v) → σ (root d) = r := by
    intro σ r h
    have := h (root d)
    have h0 : level (root d) = 0 := rfl
    rw [h0, hc.dist_eq_zero_iff] at this
    exact this.symm
  cases rooted with
  | true =>
    have : {σ : Equiv.Perm (Vertex d) |
        (true = true → σ (root d) = root d) ∧ fixedLayers d (pull σ G)}
        = {σ : Equiv.Perm (Vertex d) | ∀ v, G.dist (root d) (σ v) = level v} := by
      ext σ
      simp only [Set.mem_ofPred_eq, forall_const]
      constructor
      · rintro ⟨h1, h2⟩
        have := (fl_pull_iff hc σ).mp h2
        rwa [h1] at this
      · intro h
        have h1 := hroot σ _ h
        refine ⟨h1, (fl_pull_iff hc σ).mpr ?_⟩
        rwa [h1]
    rw [this, ncard_A, if_pos hp]
    simp
  | false =>
    have : {σ : Equiv.Perm (Vertex d) |
        (false = true → σ (root d) = root d) ∧ fixedLayers d (pull σ G)}
        = {σ : Equiv.Perm (Vertex d) | ∀ v, G.dist (σ (root d)) (σ v) = level v} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Bool.false_eq_true, false_imp_iff, true_and]
      exact fl_pull_iff hc σ
    rw [this, ncard_setOf, ncard_setOf,
      Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Vertex d) => σ (root d))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ r : Vertex d,
        ((Finset.univ.filter (fun σ : Equiv.Perm (Vertex d) =>
          ∀ v, G.dist (σ (root d)) (σ v) = level v)).filter (fun σ => σ (root d) = r)).card
        = if profile d G r then ∏ i, (d i).factorial else 0 := by
      intro r
      rw [← ncard_A G r, ncard_setOf]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact h
      · intro h
        have h1 := hroot σ r h
        exact ⟨by rwa [h1], h1⟩
    simp only [hfib]
    simp [Finset.sum_ite, mul_comm]

theorem mem_isoClass {rooted : Bool} {G J : Graph d} :
    J ∈ isoClass d rooted G ↔
      ∃ ρ : Equiv.Perm (Vertex d), (rooted = true → ρ (root d) = root d) ∧ J = pull ρ G := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.symm.toEquiv, fun hr => ?_, ?_⟩
    · exact e.symm_apply_eq.mpr (he hr).symm
    · ext u v
      exact (e.symm.map_adj_iff).symm
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨(pullIso ρ G).symm, fun hr => ?_⟩
    show ρ.symm (root d) = root d
    rw [Equiv.symm_apply_eq]
    exact (hρ hr).symm

theorem isoClass_pull {rooted : Bool} (G : Graph d) {ρ : Equiv.Perm (Vertex d)}
    (hρ : rooted = true → ρ (root d) = root d) :
    isoClass d rooted (pull ρ G) = isoClass d rooted G := by
  ext J
  rw [mem_isoClass, mem_isoClass]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨ρ * τ, fun hr => by rw [Equiv.Perm.mul_apply, hτ hr, hρ hr], (pull_mul ρ τ G).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨ρ⁻¹ * τ, fun hr => ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hτ hr, Equiv.Perm.inv_eq_iff_eq]
      exact (hρ hr).symm
    · rw [pull_mul, ← pull_mul ρ ρ⁻¹, mul_inv_cancel, pull_one]

theorem aut_eq {rooted : Bool} (G0 : Graph d) {ρ : Equiv.Perm (Vertex d)}
    (hρ : rooted = true → ρ (root d) = root d) :
    automorphisms d rooted (pull ρ G0)
      = {σ : Equiv.Perm (Vertex d) |
          (rooted = true → σ (root d) = root d) ∧ pull σ G0 = pull ρ G0}.ncard := by
  unfold automorphisms
  rw [← Set.ncard_image_of_injective _ (mul_right_injective ρ)]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨fun hr => by rw [Equiv.Perm.mul_apply, hp1 hr, hρ hr], ?_⟩
    rw [pull_mul]
    ext u v
    exact hp2 u v
  · rintro ⟨h1, h2⟩
    refine ⟨ρ⁻¹ * σ, ⟨fun hr => ?_, fun u v => ?_⟩, by simp⟩
    · rw [Equiv.Perm.mul_apply, h1 hr, Equiv.Perm.inv_eq_iff_eq]
      exact (hρ hr).symm
    · have : pull (ρ⁻¹ * σ) (pull ρ G0) = pull ρ G0 := by
        rw [pull_mul, ← pull_mul ρ ρ⁻¹, mul_inv_cancel, pull_one, h2]
      exact iff_of_eq (congrArg (fun H : Graph d => H.Adj u v) this)

theorem w_pull (G0 : Graph d) (ρ : Equiv.Perm (Vertex d)) :
    {v : Vertex d | profile d (pull ρ G0) v}.ncard = {v : Vertex d | profile d G0 v}.ncard := by
  rw [← ncard_pre ρ {v : Vertex d | profile d G0 v}]
  congr 1
  ext v
  exact (profile_iso (pullIso ρ G0) v).symm

theorem fiber_sum (rooted trees : Bool) (cap : Option ℕ) {G0 : Graph d}
    (hc0 : graphConditions trees cap G0) (hf0 : fixedLayers d G0) (t : Finset (Graph d))
    (ht : ∀ G, G ∈ t ↔ (graphConditions trees cap G ∧ fixedLayers d G) ∧
      isoClass d rooted G = isoClass d rooted G0) :
    ∑ G ∈ t, (automorphisms d rooted G : ℚ) /
        (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
      = ∏ i : Fin k, ((d i).factorial : ℚ) := by
  classical
  have hw0ne : (if rooted = true then 1 else ({v : Vertex d | profile d G0 v}.ncard : ℚ)) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · have : {v : Vertex d | profile d G0 v}.ncard ≠ 0 :=
        Set.ncard_ne_zero_of_mem (a := root d) (fl_profile hf0)
      exact_mod_cast this
  let T : Finset (Equiv.Perm (Vertex d)) := Finset.univ.filter
    (fun σ => (rooted = true → σ (root d) = root d) ∧ fixedLayers d (pull σ G0))
  have hT : (T.card : ℚ) = (∏ i : Fin k, ((d i).factorial : ℚ)) *
      (if rooted = true then 1 else ({v : Vertex d | profile d G0 v}.ncard : ℚ)) := by
    have h := count_T rooted hc0.1 (fl_profile hf0)
    rw [ncard_setOf] at h
    have h' : T.card = _ := h
    rw [h']
    push_cast
    rfl
  have hmaps : ∀ σ ∈ T, pull σ G0 ∈ t := by
    intro σ hσ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [ht]
    exact ⟨⟨cond_iso (pullIso σ G0).symm hc0, hσ.2⟩, isoClass_pull G0 hσ.1⟩
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun σ => pull σ G0) hmaps
  have hterm : ∀ G ∈ t, (automorphisms d rooted G : ℚ) /
        (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
      = ((T.filter (fun σ => pull σ G0 = G)).card : ℚ) /
        (if rooted = true then 1 else ({v : Vertex d | profile d G0 v}.ncard : ℚ)) := by
    intro G hG
    rw [ht] at hG
    obtain ⟨⟨hGc, hGf⟩, hcls⟩ := hG
    have hmem : G ∈ isoClass d rooted G0 := by
      rw [← hcls, mem_isoClass]
      exact ⟨1, fun _ => rfl, (pull_one G).symm⟩
    obtain ⟨ρ, hρ, rfl⟩ := mem_isoClass.mp hmem
    rw [aut_eq G0 hρ, w_pull, ncard_setOf]
    congr 3
    ext σ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hGf⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, ← hcard, hT, mul_div_assoc,
    div_self hw0ne, mul_one]

theorem key (d : Fin k → ℕ) (rooted trees : Bool) (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  classical
  unfold labeledSum classCount
  have hM : (∏ i : Fin k, ((d i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hM, ← Finset.sum_filter]
  have hC : isoClass d rooted '' {G : Graph d | graphConditions trees cap G ∧
      ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r}
      = ↑((Finset.univ.filter (fun G : Graph d =>
          graphConditions trees cap G ∧ fixedLayers d G)).image (isoClass d rooted)) := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨G1, ⟨hc, r, hr, hp⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_perm hp
      have hσr : σ (root d) = r := by
        have := hσ (root d)
        have h0 : level (root d) = 0 := rfl
        rw [h0, hc.1.dist_eq_zero_iff] at this
        exact this.symm
      exact ⟨pull σ G1, ⟨cond_iso (pullIso σ G1).symm hc,
        (fl_pull_iff hc.1 σ).mpr (by rwa [hσr])⟩, isoClass_pull G1 (fun h => hσr.trans (hr h))⟩
    · rintro ⟨G, ⟨hc, hf⟩, rfl⟩
      exact ⟨G, ⟨hc, root d, fun _ => rfl, fl_profile hf⟩, rfl⟩
  rw [hC, Set.ncard_coe_finset, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_image' _ (fun G0 hG0 => ?_)
  rw [Finset.mem_filter] at hG0
  exact (fiber_sum rooted trees cap hG0.2.1 hG0.2.2 _
    (fun G => by simp [Finset.mem_filter])).symm

end Aux136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨Aux136648.key d true true none, Aux136648.key d true true (some c),
    Aux136648.key d false false none⟩
