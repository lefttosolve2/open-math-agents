import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.P_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H1

open Finset OMA.S_opg_3_flow_conjecture
open scoped BigOperators

private lemma adjAvoiding_symm {V E : Type} {tail head : E → V} {S : Finset E} {u w : V}
    (h : AdjAvoiding tail head S u w) : AdjAvoiding tail head S w u := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma reflTransGen_adj_symm {V E : Type} {tail head : E → V} {S : Finset E} {u w : V}
    (h : Relation.ReflTransGen (AdjAvoiding tail head S) u w) :
    Relation.ReflTransGen (AdjAvoiding tail head S) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (adjAvoiding_symm hstep)).trans ih

private lemma edgeConnected_transport {V₁ E₁ V₂ E₂ : Type}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (t₁ h₁ : E₁ → V₁) (k : ℕ)
    (hc : EdgeConnected t₁ h₁ k) :
    EdgeConnected (fun e => eV (t₁ (eE.symm e))) (fun e => eV (h₁ (eE.symm e))) k := by
  classical
  intro S₂ hS₂ u₂ w₂
  let S₁ : Finset E₁ := S₂.map eE.symm.toEmbedding
  have hS₁ : S₁.card < k := by simpa [S₁] using hS₂
  have hpath := hc S₁ hS₁ (eV.symm u₂) (eV.symm w₂)
  have lift : ∀ {a b : V₁},
      Relation.ReflTransGen (AdjAvoiding t₁ h₁ S₁) a b →
      Relation.ReflTransGen
        (AdjAvoiding (fun e => eV (t₁ (eE.symm e))) (fun e => eV (h₁ (eE.symm e))) S₂)
        (eV a) (eV b) := by
    intro a b hp
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, hdir⟩
      refine ih.tail ⟨eE e, ?_, ?_⟩
      · intro hmem
        apply he
        exact Finset.mem_map.mpr ⟨eE e, hmem, by simp⟩
      · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact Or.inl ⟨by simp [ht], by simp [hh]⟩
        · exact Or.inr ⟨by simp [ht], by simp [hh]⟩
  simpa using lift hpath

private lemma nextMod_inj {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : Fin d => (⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩ : Fin d)) := by
  intro i j h
  have hv : (i.val + 1) % d = (j.val + 1) % d := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases hi1 : i.val + 1 = d <;> by_cases hj1 : j.val + 1 = d
  · omega
  · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma nextMod_surj {d : ℕ} (hd : 0 < d) :
    Function.Surjective (fun i : Fin d => (⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩ : Fin d)) :=
  (Finite.injective_iff_surjective).mp (nextMod_inj hd)

theorem solve : OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V E _ _ _ tail head h4 _ hnoflow
  -- Step 1: V has at least two distinct vertices (otherwise constant 1 is a 3-flow)
  have htwo : ∃ u w : V, u ≠ w := by
    by_contra h
    push_neg at h
    apply hnoflow
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun v => ?_⟩
    congr 1
    ext e
    simp [h (head e) (tail e)]
  -- Step 2: Half-edges V' = E × Bool and owner map
  let V' := E × Bool
  let owner : V' → V := fun x => if x.2 then head x.1 else tail x.1
  let Fiber (v : V) := {x : V' // owner x = v}
  let d (v : V) : ℕ := Fintype.card (Fiber v)
  have hd4 : ∀ v : V, 4 ≤ d v := by
    intro v
    obtain ⟨u, w, huw⟩ := htwo
    have hex : ∃ z : V, z ≠ v := by
      by_cases hvu : u = v
      · exact ⟨w, fun h => huw (hvu.trans h.symm)⟩
      · exact ⟨u, hvu⟩
    obtain ⟨z, hzv⟩ := hex
    let Inc : Finset E := Finset.univ.filter (fun e => tail e = v ∨ head e = v)
    have hInc4 : 4 ≤ Inc.card := by
      by_contra hlt
      have hpath := h4 Inc (by omega) v z
      have hstay : ∀ {a b : V},
          Relation.ReflTransGen (AdjAvoiding tail head Inc) a b → a = v → b = v := by
        intro a b hp
        induction hp with
        | refl => intro ha; exact ha
        | tail _ hstep ih =>
          intro ha
          have hmid := ih ha
          subst hmid
          rcases hstep with ⟨e, he, ⟨ht, _⟩ | ⟨_, hh⟩⟩
          · exact False.elim (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩))
          · exact False.elim (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩))
      exact hzv (hstay hpath rfl)
    let f : {e : E // e ∈ Inc} → Fiber v := fun e =>
      if hh : head e.1 = v then ⟨(e.1, true), by simp [owner, hh]⟩
      else ⟨(e.1, false), by
        have hmem := (Finset.mem_filter.mp e.2).2
        have ht : tail e.1 = v := hmem.resolve_right hh
        simp [owner, ht]⟩
    have hf_inj : Function.Injective f := by
      intro e₁ e₂ heq
      have h1 : (f e₁).1.1 = (f e₂).1.1 := congrArg (fun p => p.1.1) heq
      dsimp [f] at h1
      by_cases h1h : head e₁.1 = v <;> by_cases h2h : head e₂.1 = v <;>
        simp [h1h, h2h] at h1 <;> exact h1
    have hle : Inc.card ≤ d v := by
      simpa [d, Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
    omega
  have hd_pos : ∀ v : V, 0 < d v := fun v => by have := hd4 v; omega
  -- Step 3: Cyclic enumeration of each fiber
  let eF (v : V) : Fin (d v) ≃ Fiber v := (Fintype.equivFin (Fiber v)).symm
  let nxt (v : V) (i : Fin (d v)) : Fin (d v) := ⟨(i.val + 1) % d v, Nat.mod_lt _ (hd_pos v)⟩
  -- Step 4: Expanded multigraph E' = E ⊕ (Σ v, Fin (d v) × Bool)
  let E' := E ⊕ (Σ v : V, Fin (d v) × Bool)
  let tail' : E' → V'
    | Sum.inl e => (e, false)
    | Sum.inr ⟨v, i, _⟩ => (eF v i).1
  let head' : E' → V'
    | Sum.inl e => (e, true)
    | Sum.inr ⟨v, i, _⟩ => (eF v (nxt v i)).1
  -- Step 5: Exact degree 5 at every vertex x : V'
  have hdeg5 : ∀ x : V',
      (Finset.univ.filter (fun e => tail' e = x)).card +
      (Finset.univ.filter (fun e => head' e = x)).card = 5 := by
    intro x
    let v := owner x
    let i : Fin (d v) := (eF v).symm ⟨x, rfl⟩
    have hi : (eF v i).1 = x := by simp [i]
    obtain ⟨ip, hip⟩ := nextMod_surj (hd_pos v) i
    have hip' : (eF v (nxt v ip)).1 = x := by
      have hip_eq : nxt v ip = i := hip
      rw [hip_eq, hi]
    have hsplit : ∀ (P : E' → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter (fun e : E => P (Sum.inl e))).card +
          (Finset.univ.filter (fun q : Σ w : V, Fin (d w) × Bool => P (Sum.inr q))).card := by
      intro P _
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
      exact Fintype.sum_sum_type (fun e : E' => if P e then 1 else 0)
    have ht_eq := hsplit (fun e => tail' e = x)
    have hh_eq := hsplit (fun e => head' e = x)
    have ht_inl : (Finset.univ.filter (fun e : E => tail' (Sum.inl e) = x)).card =
        if x.2 = false then 1 else 0 := by
      rcases x with ⟨ex, bx⟩
      cases bx
      · have : (Finset.univ.filter (fun e : E => (e, false) = (ex, false))) = {ex} := by
          ext e; simp
        simp [tail', this]
      · have : (Finset.univ.filter (fun e : E => (e, false) = (ex, true))) = ∅ := by
          ext e; simp
        simp [tail', this]
    have hh_inl : (Finset.univ.filter (fun e : E => head' (Sum.inl e) = x)).card =
        if x.2 = true then 1 else 0 := by
      rcases x with ⟨ex, bx⟩
      cases bx
      · have : (Finset.univ.filter (fun e : E => (e, true) = (ex, false))) = ∅ := by
          ext e; simp
        simp [head', this]
      · have : (Finset.univ.filter (fun e : E => (e, true) = (ex, true))) = {ex} := by
          ext e; simp
        simp [head', this]
    have ht_inr : (Finset.univ.filter (fun q : Σ w : V, Fin (d w) × Bool =>
        tail' (Sum.inr q) = x)).card = 2 := by
      have hset : Finset.univ.filter (fun q : Σ w : V, Fin (d w) × Bool => tail' (Sum.inr q) = x) =
          {⟨v, i, false⟩, ⟨v, i, true⟩} := by
        ext ⟨w, j, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, tail']
        constructor
        · intro heq
          have hw : w = v := by
            have h1 := (eF w j).2
            rw [heq] at h1
            exact h1.symm
          subst hw
          have hj : j = i := (eF v).injective (Subtype.ext (heq.trans hi.symm))
          subst hj
          cases b <;> simp
        · rintro (h | h) <;> cases h <;> exact hi
      rw [hset, Finset.card_pair]
      intro h
      cases h
    have hh_inr : (Finset.univ.filter (fun q : Σ w : V, Fin (d w) × Bool =>
        head' (Sum.inr q) = x)).card = 2 := by
      have hset : Finset.univ.filter (fun q : Σ w : V, Fin (d w) × Bool => head' (Sum.inr q) = x) =
          {⟨v, ip, false⟩, ⟨v, ip, true⟩} := by
        ext ⟨w, j, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, head']
        constructor
        · intro heq
          have hw : w = v := by
            have h1 := (eF w (nxt w j)).2
            rw [heq] at h1
            exact h1.symm
          subst hw
          have hj : nxt v j = nxt v ip := (eF v).injective (Subtype.ext (heq.trans hip'.symm))
          have hj' : j = ip := nextMod_inj (hd_pos v) hj
          subst hj'
          cases b <;> simp
        · rintro (h | h) <;> cases h <;> exact hip'
      rw [hset, Finset.card_pair]
      intro h
      cases h
    rw [ht_eq, hh_eq, ht_inl, hh_inl, ht_inr, hh_inr]
    cases x.2 <;> simp
  -- Step 6: EdgeConnected tail' head' 4
  have h4' : EdgeConnected tail' head' 4 := by
    intro S' hS' x y
    -- Fiber connectivity: within each Fiber v, all vertices are connected in G' \ S'
    have hfiber : ∀ (v : V) (i j : Fin (d v)),
        Relation.ReflTransGen (AdjAvoiding tail' head' S') (eF v i).1 (eF v j).1 := by
      intro v
      let bad : Finset (Fin (d v)) := Finset.univ.filter (fun k =>
        Sum.inr ⟨v, k, false⟩ ∈ S' ∧ Sum.inr ⟨v, k, true⟩ ∈ S')
      have hbad_le : bad.card ≤ 1 := by
        let g : {k : Fin (d v) // k ∈ bad} × Bool → {e : E' // e ∈ S'} := fun p =>
          ⟨Sum.inr ⟨v, p.1.1, p.2⟩, by
            have hm := (Finset.mem_filter.mp p.1.2).2
            cases p.2
            · exact hm.1
            · exact hm.2⟩
        have hg_inj : Function.Injective g := by
          rintro ⟨⟨k₁, hk₁⟩, b₁⟩ ⟨⟨k₂, hk₂⟩, b₂⟩ h
          have h1 := congrArg Subtype.val h
          dsimp [g] at h1
          cases h1
          rfl
        have hcard := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hcard
        omega
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (d v), ∀ k ∈ bad, k = k₀ := by
        by_cases hne : bad.Nonempty
        · obtain ⟨k₀, hk₀⟩ := hne
          refine ⟨k₀, fun k hk => ?_⟩
          have h1 : bad.card = 1 := by
            have := Finset.card_pos.mpr ⟨k₀, hk₀⟩
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          rw [ha] at hk hk₀
          exact (Finset.mem_singleton.mp hk).trans (Finset.mem_singleton.mp hk₀).symm
        · exact ⟨⟨0, hd_pos v⟩, fun k hk => False.elim (hne ⟨k, hk⟩)⟩
      have hstep_ok : ∀ k : Fin (d v), k ≠ k₀ →
          AdjAvoiding tail' head' S' (eF v k).1 (eF v (nxt v k)).1 := by
        intro k hk
        have hnb : k ∉ bad := fun hm => hk (hk₀ k hm)
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hnb
        rcases hnb with hnf | hnt
        · exact ⟨Sum.inr ⟨v, k, false⟩, hnf, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Sum.inr ⟨v, k, true⟩, hnt, Or.inl ⟨rfl, rfl⟩⟩
      let pos (t : ℕ) : Fin (d v) := ⟨(k₀.val + 1 + t) % d v, Nat.mod_lt _ (hd_pos v)⟩
      have hreach : ∀ t : ℕ, t < d v →
          Relation.ReflTransGen (AdjAvoiding tail' head' S')
            (eF v (pos 0)).1 (eF v (pos t)).1 := by
        intro t
        induction t with
        | zero => intro _; exact .refl
        | succ t ih =>
          intro hlt
          have hprev := ih (by omega)
          have hne : pos t ≠ k₀ := by
            intro heq
            have hv : (k₀.val + 1 + t) % d v = k₀.val := congrArg Fin.val heq
            have hklt := k₀.isLt
            have hdiv : (k₀.val + (1 + t)) % d v = k₀.val := by
              simpa [Nat.add_assoc] using hv
            by_cases hsum : k₀.val + (1 + t) < d v
            · rw [Nat.mod_eq_of_lt hsum] at hdiv; omega
            · have hsum2 : k₀.val + (1 + t) < 2 * d v := by omega
              have hmod : (k₀.val + (1 + t)) % d v = k₀.val + (1 + t) - d v := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hnxt : nxt v (pos t) = pos (t + 1) := by
            apply Fin.ext
            change ((k₀.val + 1 + t) % d v + 1) % d v = (k₀.val + 1 + (t + 1)) % d v
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hst := hstep_ok (pos t) hne
          rw [hnxt] at hst
          exact hprev.tail hst
      have hreach_all : ∀ i : Fin (d v),
          Relation.ReflTransGen (AdjAvoiding tail' head' S')
            (eF v (pos 0)).1 (eF v i).1 := by
        intro i
        let t := (i.val + d v - (k₀.val + 1) % d v) % d v
        have ht : t < d v := Nat.mod_lt _ (hd_pos v)
        have hpos : pos t = i := by
          apply Fin.ext
          change (k₀.val + 1 + t) % d v = i.val
          have hilt := i.isLt
          have hrem : (k₀.val + 1) % d v < d v := Nat.mod_lt _ (hd_pos v)
          have h2 : (k₀.val + 1) % d v + (i.val + d v - (k₀.val + 1) % d v) = i.val + d v := by
            omega
          rw [Nat.add_mod (k₀.val + 1) t (d v)]
          dsimp [t]
          rw [Nat.mod_mod, Nat.add_mod_mod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
        rw [← hpos]
        exact hreach t ht
      intro i j
      exact (reflTransGen_adj_symm (hreach_all i)).trans (hreach_all j)
    have hfiber' : ∀ {a b : V'}, owner a = owner b →
        Relation.ReflTransGen (AdjAvoiding tail' head' S') a b := by
      intro a b hab
      let v := owner a
      let ia := (eF v).symm ⟨a, rfl⟩
      let ib := (eF v).symm ⟨b, hab.symm⟩
      have hia : (eF v ia).1 = a := by simp [ia]
      have hib : (eF v ib).1 = b := by simp [ib]
      rw [← hia, ← hib]
      exact hfiber v ia ib
    -- Lift a path in G \ S to G' \ S'
    let S : Finset E := Finset.univ.filter (fun e => Sum.inl e ∈ S')
    have hS : S.card < 4 := by
      let inj : {e : E // e ∈ S} → {e' : E' // e' ∈ S'} := fun e =>
        ⟨Sum.inl e.1, (Finset.mem_filter.mp e.2).2⟩
      have hinj : Function.Injective inj := by
        intro e₁ e₂ h
        have h1 := congrArg Subtype.val h
        exact Subtype.ext (Sum.inl.inj h1)
      have hle := Fintype.card_le_of_injective inj hinj
      simp only [Fintype.card_coe] at hle
      omega
    have hGpath := h4 S hS (owner x) (owner y)
    have hlift : ∀ {u w : V},
        Relation.ReflTransGen (AdjAvoiding tail head S) u w →
        ∀ a b : V', owner a = u → owner b = w →
        Relation.ReflTransGen (AdjAvoiding tail' head' S') a b := by
      intro u w hp
      induction hp with
      | refl =>
        intro a b ha hb
        exact hfiber' (ha.trans hb.symm)
      | @tail w₁ w₂ _ hstep ih =>
        intro a b ha hb
        rcases hstep with ⟨e, he, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · have he' : Sum.inl e ∉ S' := fun hm =>
            he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have h1 := ih a (e, false) ha (by simp [owner, ht])
          have h2 : AdjAvoiding tail' head' S' (e, false) (e, true) :=
            ⟨Sum.inl e, he', Or.inl ⟨rfl, rfl⟩⟩
          have h3 : Relation.ReflTransGen (AdjAvoiding tail' head' S') (e, true) b :=
            hfiber' (by simp [owner, hh, hb])
          exact (h1.tail h2).trans h3
        · have he' : Sum.inl e ∉ S' := fun hm =>
            he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have h1 := ih a (e, true) ha (by simp [owner, hh])
          have h2 : AdjAvoiding tail' head' S' (e, true) (e, false) :=
            ⟨Sum.inl e, he', Or.inr ⟨rfl, rfl⟩⟩
          have h3 : Relation.ReflTransGen (AdjAvoiding tail' head' S') (e, false) b :=
            hfiber' (by simp [owner, ht, hb])
          exact (h1.tail h2).trans h3
    exact hlift hGpath x y rfl rfl
  -- Step 7: No nowhere-zero ZMod 3-flow on (tail', head')
  have hnoflow' : ¬ ∃ g' : E' → ZMod 3, (∀ e', g' e' ≠ 0) ∧
      ∀ x : V', (∑ e' ∈ Finset.univ.filter (fun e' => head' e' = x), g' e') =
        ∑ e' ∈ Finset.univ.filter (fun e' => tail' e' = x), g' e' := by
    rintro ⟨g', hnz, hbal⟩
    apply hnoflow
    refine ⟨fun e => g' (Sum.inl e), fun e => hnz (Sum.inl e), fun v => ?_⟩
    have hsum : ∑ x ∈ Finset.univ.filter (fun x : V' => owner x = v),
        (∑ e' ∈ Finset.univ.filter (fun e' => head' e' = x), g' e') =
      ∑ x ∈ Finset.univ.filter (fun x : V' => owner x = v),
        (∑ e' ∈ Finset.univ.filter (fun e' => tail' e' = x), g' e') :=
      Finset.sum_congr rfl (fun x _ => hbal x)
    have hcollapse : ∀ f : E' → V',
        ∑ x ∈ Finset.univ.filter (fun x : V' => owner x = v),
          (∑ e' ∈ Finset.univ.filter (fun e' => f e' = x), g' e') =
        ∑ e' : E', if owner (f e') = v then g' e' else 0 := by
      intro f
      have h1 : ∀ x : V', (∑ e' ∈ Finset.univ.filter (fun e' => f e' = x), g' e') =
          ∑ e' : E', if f e' = x then g' e' else 0 := fun x => Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e' _
      rw [Finset.sum_ite_eq]
      simp
    rw [hcollapse head', hcollapse tail'] at hsum
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    have hinr_eq :
        (∑ q : Σ w : V, Fin (d w) × Bool,
          if owner (head' (Sum.inr q)) = v then g' (Sum.inr q) else 0) =
        (∑ q : Σ w : V, Fin (d w) × Bool,
          if owner (tail' (Sum.inr q)) = v then g' (Sum.inr q) else 0) := by
      apply Finset.sum_congr rfl
      rintro ⟨w, i, b⟩ _
      have h1 : owner (head' (Sum.inr ⟨w, i, b⟩)) = w := (eF w (nxt w i)).2
      have h2 : owner (tail' (Sum.inr ⟨w, i, b⟩)) = w := (eF w i).2
      rw [h1, h2]
    rw [hinr_eq] at hsum
    have hinl_eq := add_right_cancel hsum
    simpa only [Finset.sum_filter, tail', head', owner, Bool.false_eq_true, ite_true, ite_false]
      using hinl_eq
  -- Step 8: Reindex V' ≃ Fin n and E' ≃ Fin m
  let n := Fintype.card V'
  let m := Fintype.card E'
  let eV : V' ≃ Fin n := Fintype.equivFin V'
  let eE : E' ≃ Fin m := Fintype.equivFin E'
  let t : Fin m → Fin n := fun e => eV (tail' (eE.symm e))
  let h : Fin m → Fin n := fun e => eV (head' (eE.symm e))
  refine ⟨n, m, t, h, edgeConnected_transport eV eE tail' head' 4 h4', ?_, ?_⟩
  · intro u
    let x := eV.symm u
    have ht_card : (Finset.univ.filter (fun e : Fin m => t e = u)).card =
        (Finset.univ.filter (fun e' : E' => tail' e' = x)).card := by
      refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t] at he ⊢
        exact eV.injective (by simpa [x] using he)
      · intro e₁ _ e₂ _ heq; exact eE.symm.injective heq
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        simp [t, he', x]
    have hh_card : (Finset.univ.filter (fun e : Fin m => h e = u)).card =
        (Finset.univ.filter (fun e' : E' => head' e' = x)).card := by
      refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] at he ⊢
        exact eV.injective (by simpa [x] using he)
      · intro e₁ _ e₂ _ heq; exact eE.symm.injective heq
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        simp [h, he', x]
    rw [ht_card, hh_card]
    exact hdeg5 x
  · rintro ⟨g, hnz, hbal⟩
    apply hnoflow'
    refine ⟨fun e' => g (eE e'), fun e' => hnz (eE e'), fun x => ?_⟩
    have hb := hbal (eV x)
    have hsum_eq : ∀ (f : E' → V'),
        (∑ e ∈ Finset.univ.filter (fun e : Fin m => eV (f (eE.symm e)) = eV x), g e) =
        (∑ e' ∈ Finset.univ.filter (fun e' : E' => f e' = x), g (eE e')) := by
      intro f
      refine Finset.sum_bij (fun e _ => eE.symm e) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact eV.injective he
      · intro e₁ _ e₂ _ heq; exact eE.symm.injective heq
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        simp [he']
      · intro e _; simp
    rw [← hsum_eq head', ← hsum_eq tail']
    exact hb

end OMA.P_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1.H1 :=
  OMA.P_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H1.solve
