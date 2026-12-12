import OMAStatements.S_mo_485321
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext
/- Crux. For every K : Type u with Field K and DecidableEq K, every n : ℕ,
   every C : StableCurve K n, and every φ ψ : StableCurveAut C,
   φ.perm = ψ.perm implies φ.vertPerm = ψ.vertPerm. -/

open OMA.S_mo_485321
open Function SimpleGraph

namespace OMA.Proof485321

variable {K : Type*} [Field K] {n : ℕ}

private def dualGraph (C : StableCurve K n) : SimpleGraph (Fin (C.numEdges + 1)) where
  Adj := DualAdj C.end0 C.end1
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.elim (fun ⟨a,b⟩ => Or.inr ⟨a,b⟩) (fun ⟨a,b⟩ => Or.inl ⟨a,b⟩)⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ => C.no_loop e (h.elim (fun ⟨a,b⟩ => a.trans b.symm) (fun ⟨a,b⟩ => a.trans b.symm))⟩

private theorem dualReachable (C : StableCurve K n) (u v : Fin (C.numEdges + 1)) :
    (dualGraph C).Reachable u v := by
  induction C.connected u v with
  | refl => exact ⟨Walk.nil⟩
  | step _ h ih => exact ⟨ih.some.concat h⟩

private def Incident (C : StableCurve K n) (e : Fin C.numEdges)
    (v : Fin (C.numEdges + 1)) : Prop := C.end0 e = v ∨ C.end1 e = v

private theorem closerEdge (C : StableCurve K n) {r v : Fin (C.numEdges + 1)} (hv : v ≠ r) :
    ∃ e w, Incident C e v ∧ Incident C e w ∧ (dualGraph C).dist w r < (dualGraph C).dist v r := by
  obtain ⟨p,hp⟩ := (dualReachable C v r).exists_walk_length_eq_dist
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ w _ h p =>
    have hd := (dualGraph C).dist_le p
    change p.length + 1 = _ at hp
    obtain ⟨e, h⟩ := h
    exact ⟨e,w,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),
      h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1), by omega⟩

private theorem incident_pair (C : StableCurve K n) {e : Fin C.numEdges} {u v}
    (hu : Incident C e u) (hv : Incident C e v) (hne : u ≠ v) :
    (C.end0 e = u ∧ C.end1 e = v) ∨ (C.end0 e = v ∧ C.end1 e = u) := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> grind

private noncomputable def parentEdge (C : StableCurve K n) (r : Fin (C.numEdges + 1))
    (v : {v : Fin (C.numEdges + 1) // v ≠ r}) : Fin C.numEdges :=
  Classical.choose (closerEdge C v.property)

private theorem parentEdge_spec (C : StableCurve K n) (r : Fin (C.numEdges + 1))
    (v : {v : Fin (C.numEdges + 1) // v ≠ r}) :
    ∃ w, Incident C (parentEdge C r v) v ∧ Incident C (parentEdge C r v) w ∧
      (dualGraph C).dist w r < (dualGraph C).dist v r :=
  Classical.choose_spec (closerEdge C v.property)

private theorem parentEdge_bijective (C : StableCurve K n) (r : Fin (C.numEdges + 1)) :
    Bijective (parentEdge C r) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, ?_⟩
  · intro v u he
    by_contra hne
    have huv : v.val ≠ u.val := fun h => hne (Subtype.ext h)
    obtain ⟨w,hv,hw,hlt⟩ := parentEdge_spec C r v
    obtain ⟨z,hu,hz,hlt'⟩ := parentEdge_spec C r u
    rw [← he] at hu hz
    have hp := incident_pair C hv hu huv
    have hvw : v.val ≠ w := fun h => by simp [← h] at hlt
    have huz : u.val ≠ z := fun h => by simp [← h] at hlt'
    have hwu : w = u.val := by rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hw with h | h <;> grind
    have hzv : z = v.val := by rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hz with h | h <;> grind
    rw [hwu] at hlt
    rw [hzv] at hlt'
    omega
  · simp [Fintype.card_subtype_compl]

private noncomputable def rootEquiv (C : StableCurve K n) (r : Fin (C.numEdges + 1)) :
    {v : Fin (C.numEdges + 1) // v ≠ r} ≃ Fin C.numEdges :=
  Equiv.ofBijective _ (parentEdge_bijective C r)

private noncomputable def rootTarget (C : StableCurve K n) (r : Fin (C.numEdges + 1))
    (e : Fin C.numEdges) : Fin (C.numEdges + 1) :=
  ((rootEquiv C r).symm e).val

private theorem rootTarget_spec (C : StableCurve K n) (r : Fin (C.numEdges + 1))
    (e : Fin C.numEdges) : rootTarget C r e ≠ r ∧ Incident C e (rootTarget C r e) ∧
    ∀ w, Incident C e w → w ≠ rootTarget C r e →
      (dualGraph C).dist w r < (dualGraph C).dist (rootTarget C r e) r := by
  let v := (rootEquiv C r).symm e
  have he : parentEdge C r v = e := (rootEquiv C r).apply_symm_apply e
  obtain ⟨z,hv,hz,hlt⟩ := parentEdge_spec C r v
  rw [he] at hv hz
  refine ⟨v.property, hv, fun w hw hn => ?_⟩
  have hzv : v.val ≠ z := fun h => by simp [← h] at hlt
  have hp := incident_pair C hv hw hn.symm
  have : w = z := by rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hz with h | h <;> grind
  simpa [rootTarget, v, this] using hlt

private theorem rootTarget_inj (C : StableCurve K n) (r : Fin (C.numEdges + 1)) :
    Injective (rootTarget C r) :=
  fun _ _ h => (rootEquiv C r).symm.injective (Subtype.ext h)

private theorem rootTarget_unique (C : StableCurve K n) (r : Fin (C.numEdges + 1))
    (f : Fin C.numEdges → Fin (C.numEdges + 1)) (hf : Injective f)
    (hr : ∀ e, f e ≠ r) (hi : ∀ e, Incident C e (f e)) : f = rootTarget C r := by
  funext e
  generalize hd : (dualGraph C).dist (rootTarget C r e) r = d
  induction d using Nat.strong_induction_on generalizing e with
  | h d ih =>
    by_contra hne
    by_cases hfr : f e = r
    · exact hr e hfr
    have hw := (rootTarget_spec C r e).2.2 (f e) (hi e) hne
    let v : {v : Fin (C.numEdges + 1) // v ≠ r} := ⟨f e,hfr⟩
    let e' := (rootEquiv C r) v
    have he' : rootTarget C r e' = f e :=
      congrArg Subtype.val ((rootEquiv C r).symm_apply_apply v)
    have he'' := ih _ (by simpa [he', hd] using hw) e' rfl
    have heq : e' = e := hf (he''.trans he')
    exact hne (heq ▸ he').symm

private theorem rootTarget_of_other (C : StableCurve K n) {r s : Fin (C.numEdges + 1)}
    {e : Fin C.numEdges} (hr : Incident C e r) (hs : Incident C e s) (hne : r ≠ s) :
    rootTarget C r e = s := by
  obtain ⟨ha,hb⟩ := (rootTarget_spec C r e)
  rcases incident_pair C hr hs hne with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hb.1 with h | h <;> grind

private theorem rootTarget_reroot (C : StableCurve K n) {r s : Fin (C.numEdges + 1)}
    {e : Fin C.numEdges} (hr : Incident C e r) (hs : Incident C e s) (hne : r ≠ s) :
    ∀ f : Fin C.numEdges, f ≠ e → rootTarget C r f = rootTarget C s f := by
  classical
  let F := fun f => if f = e then r else rootTarget C r f
  have hF : F = rootTarget C s := by
    apply rootTarget_unique C s
    · intro a b h
      by_cases ha : a = e <;> by_cases hb : b = e
      · exact ha.trans hb.symm
      · simp [F,ha,hb] at h
        exact ((rootTarget_spec C r b).1 h.symm).elim
      · simp [F,ha,hb] at h
        exact ((rootTarget_spec C r a).1 h).elim
      · apply rootTarget_inj C r
        simpa [F,ha,hb] using h
    · intro f
      by_cases hf : f = e
      · simpa [F,hf] using hne
      · simp [F,hf]
        intro he
        exact hf (rootTarget_inj C r (he.trans (rootTarget_of_other C hr hs hne).symm))
    · intro f
      by_cases hf : f = e
      · simpa [F,hf] using hr
      · simpa [F,hf] using (rootTarget_spec C r f).2.1
  intro f hf
  simpa [F,hf] using congrFun hF f

variable [DecidableEq K]

private theorem incident_aut {C : StableCurve K n} (φ : StableCurveAut C) (e : Fin C.numEdges)
    (v : Fin (C.numEdges + 1)) : Incident C (φ.edgePerm e) (φ.vertPerm v) ↔ Incident C e v := by
  have h := φ.edge_compat e
  cases he : φ.edgeFlip e <;> simp only [he] at h <;>
    simp [Incident, h.1, h.2.1, or_comm]

private theorem rootTarget_aut {C : StableCurve K n} (φ : StableCurveAut C)
    (r : Fin (C.numEdges + 1)) (e : Fin C.numEdges) :
    rootTarget C (φ.vertPerm r) (φ.edgePerm e) = φ.vertPerm (rootTarget C r e) := by
  let F := fun f => φ.vertPerm (rootTarget C r (φ.edgePerm.symm f))
  have hF : F = rootTarget C (φ.vertPerm r) := by
    apply rootTarget_unique
    · exact φ.vertPerm.injective.comp ((rootTarget_inj C r).comp φ.edgePerm.symm.injective)
    · exact fun f h => (rootTarget_spec C r (φ.edgePerm.symm f)).1 (φ.vertPerm.injective h)
    · intro f
      have h := (incident_aut φ (φ.edgePerm.symm f) _).2
        (rootTarget_spec C r (φ.edgePerm.symm f)).2.1
      simpa [F] using h
  simpa [F] using (congrFun hF (φ.edgePerm e)).symm

private theorem fixedVertexOrEdge (C : StableCurve K n) (φ : StableCurveAut C) :
    (∃ v, φ.vertPerm v = v) ∨ (∃ e, φ.edgePerm e = e) := by
  classical
  by_cases h : ∃ v, φ.vertPerm v = v
  · exact Or.inl h
  right
  push_neg at h
  let F := fun v => rootEquiv C (φ.vertPerm v) ⟨v, fun hv => h v hv.symm⟩
  have hF : ¬ Injective F := by
    intro hf
    have hc := Fintype.card_le_of_injective F hf
    simp at hc
  obtain ⟨u,v,he,hn⟩ : ∃ u v, F u = F v ∧ u ≠ v := by
    simpa [Function.Injective] using hF
  have hval (w) : rootTarget C (φ.vertPerm w) (F w) = w :=
    congrArg Subtype.val ((rootEquiv C (φ.vertPerm w)).symm_apply_apply _)
  have hu : Incident C (F u) u := by
    have h' := (rootTarget_spec C (φ.vertPerm u) (F u)).2.1
    rw [hval u] at h'
    exact h'
  have hv : Incident C (F u) v := by
    have h' := (rootTarget_spec C (φ.vertPerm v) (F v)).2.1
    rw [hval v] at h'
    exact he ▸ h'
  refine ⟨F u, ?_⟩
  by_contra hne
  have hh := rootTarget_reroot C ((incident_aut φ _ _).2 hu) ((incident_aut φ _ _).2 hv)
    (fun h => hn (φ.vertPerm.injective h)) (F u) (Ne.symm hne)
  rw [hval u, he, hval v] at hh
  exact hn hh

private theorem count_at_most_one {m : ℕ} {p : Fin m → Bool}
    (h : ∀ a b, p a = true → p b = true → a = b) :
    (List.finRange m).countP p ≤ 1 := by
  classical
  let L := (List.finRange m).filter p
  rw [List.countP_eq_length_filter]
  change L.length ≤ 1
  have hd : L.Nodup := (List.nodup_finRange m).filter _
  by_cases hex : ∃ a, p a = true
  · obtain ⟨a,ha⟩ := hex
    have hsub : L.toFinset ⊆ {a} := by
      intro b hb
      have hp := (List.mem_filter.1 (List.mem_toFinset.1 hb)).2
      simpa using h b a hp ha
    have hc := Finset.card_le_card hsub
    simpa [List.toFinset_card_of_nodup hd] using hc
  · have hz : (List.finRange m).countP p = 0 :=
      List.countP_eq_zero.2 (fun a _ ha => hex ⟨a,ha⟩)
    simpa [List.countP_eq_length_filter, L] using hz.le.trans (Nat.zero_le 1)

private theorem marked_of_leaf (C : StableCurve K n) (v : Fin (C.numEdges + 1))
    (hleaf : ∀ a b, Incident C a v → Incident C b v → a = b) :
    ∃ i, C.markVert i = v := by
  by_contra h
  have hm : (List.finRange n).countP (fun i => decide (C.markVert i = v)) = 0 :=
    List.countP_eq_zero.2 (fun i _ hi => h ⟨i, of_decide_eq_true hi⟩)
  have h0 := count_at_most_one (p := fun e => decide (C.end0 e = v))
    (fun a b ha hb => hleaf a b (Or.inl (of_decide_eq_true ha)) (Or.inl (of_decide_eq_true hb)))
  have h1 := count_at_most_one (p := fun e => decide (C.end1 e = v))
    (fun a b ha hb => hleaf a b (Or.inr (of_decide_eq_true ha)) (Or.inr (of_decide_eq_true hb)))
  have hs := C.stable v
  omega

private theorem exists_mark (C : StableCurve K n) : Nonempty (Fin n) := by
  let r : Fin (C.numEdges + 1) := 0
  obtain ⟨v,hv⟩ := Finite.exists_max (fun v => (dualGraph C).dist v r)
  have hl : ∀ e, Incident C e v → rootTarget C r e = v := by
    intro e he
    by_contra hn
    exact (not_lt_of_ge (hv _)) ((rootTarget_spec C r e).2.2 v he (Ne.symm hn))
  obtain ⟨i,_⟩ := marked_of_leaf C v (fun a b ha hb =>
    rootTarget_inj C r ((hl a ha).trans (hl b hb).symm))
  exact ⟨i⟩

private theorem aut_verts {C : StableCurve K n} (φ ψ : StableCurveAut C)
    (hp : φ.perm = ψ.perm) : φ.vertPerm = ψ.vertPerm := by
  classical
  obtain ⟨i⟩ := exists_mark C
  let r := C.markVert i
  have mark (j) : φ.vertPerm (C.markVert j) = ψ.vertPerm (C.markVert j) := by
    rw [← φ.mark_vert_compat, ← ψ.mark_vert_compat, hp]
  have hr : φ.vertPerm r = ψ.vertPerm r := mark i
  by_contra hh
  obtain ⟨v, hv⟩ : ∃ v, φ.vertPerm v ≠ ψ.vertPerm v := by
    simpa [Equiv.ext_iff] using hh
  let D := {v : Fin (C.numEdges + 1) // φ.vertPerm v ≠ ψ.vertPerm v}
  letI : Nonempty D := ⟨⟨v,hv⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max (fun v : D => (dualGraph C).dist v.val r)
  have hl : ∀ e, Incident C e w.val → rootTarget C r e = w.val := by
    intro e he
    by_contra hn
    let z := rootTarget C r e
    have hz : φ.vertPerm z = ψ.vertPerm z := by
      by_contra hd
      exact (not_lt_of_ge (hw ⟨z,hd⟩)) ((rootTarget_spec C r e).2.2 _ he (Ne.symm hn))
    have heq : φ.edgePerm e = ψ.edgePerm e := by
      apply rootTarget_inj C (ψ.vertPerm r)
      rw [← hr, rootTarget_aut, hr, rootTarget_aut, hz]
    have hi := (incident_aut φ e w.val).2 he
    have hj := (incident_aut ψ e w.val).2 he
    rw [heq] at hi
    have hk := (incident_aut ψ e z).2 (rootTarget_spec C r e).2.1
    have hne1 : φ.vertPerm w.val ≠ ψ.vertPerm z := by
      rw [← hz]
      exact fun h => hn (φ.vertPerm.injective h).symm
    have hne2 : ψ.vertPerm w.val ≠ ψ.vertPerm z :=
      fun h => hn (ψ.vertPerm.injective h).symm
    rcases incident_pair C hj hk hne2 with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases hi with h | h <;> grind
  obtain ⟨j,hj⟩ := marked_of_leaf C w.val (fun a b ha hb =>
    rootTarget_inj C r ((hl a ha).trans (hl b hb).symm))
  exact w.property (hj ▸ mark j)

private theorem aut_edges {C : StableCurve K n} (φ ψ : StableCurveAut C)
    (hv : φ.vertPerm = ψ.vertPerm) : φ.edgePerm = ψ.edgePerm ∧ φ.edgeFlip = ψ.edgeFlip := by
  let r : Fin (C.numEdges + 1) := 0
  have he (e) : φ.edgePerm e = ψ.edgePerm e := by
    apply rootTarget_inj C (φ.vertPerm r)
    rw [rootTarget_aut, hv, rootTarget_aut]
  refine ⟨Equiv.ext he, ?_⟩
  funext e
  have hp := φ.edge_compat e
  have hq := ψ.edge_compat e
  cases hp' : φ.edgeFlip e <;> cases hq' : ψ.edgeFlip e <;>
    simp only [hp',hq',hv,he] at hp hq ⊢ <;> grind [C.no_loop]

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K]

private def rep : ProjLine K → K × K
  | none => (1, 0)
  | some x => (x, 1)

private def bracket (x y : K × K) : K := x.1 * y.2 - x.2 * y.1
private def delta (g : Mobius K) : K := g.a * g.d - g.b * g.c
private def lin (g : Mobius K) (x : K × K) : K × K :=
  (g.a * x.1 + g.b * x.2, g.c * x.1 + g.d * x.2)

private theorem bracket_lin (g : Mobius K) (x y : K × K) :
    bracket (lin g x) (lin g y) = delta g * bracket x y := by
  simp [bracket, lin, delta]
  ring

private theorem bracket_ne {p q : ProjLine K} (h : p ≠ q) : bracket (rep p) (rep q) ≠ 0 := by
  cases p <;> cases q <;> simpa [bracket, rep, sub_eq_zero] using h

private def project (x : K × K) : ProjLine K :=
  if x.2 = 0 then none else some (x.1 / x.2)

private def scale (c : K) (x : K × K) : K × K := (c * x.1, c * x.2)

private theorem project_scale (c : K) (hc : c ≠ 0) (x : K × K) :
    project (scale c x) = project x := by simp [project, scale, hc, mul_div_mul_left]

private theorem act_project (g : Mobius K) (p : ProjLine K) :
    mobiusAct g p = project (lin g (rep p)) := by
  cases p <;> simp [project, lin, rep, mobiusAct]

private def factor (x : K × K) : K := if x.2 = 0 then x.1 else x.2

private theorem scale_project (x : K × K) : scale (factor x) (rep (project x)) = x := by
  rcases x with ⟨a,b⟩
  by_cases h : b = 0 <;> simp [project, factor, scale, rep, h, mul_div_cancel₀]

private theorem lin_rep_factor_ne (g : Mobius K) (p : ProjLine K) :
    factor (lin g (rep p)) ≠ 0 := by
  intro h
  have hz := scale_project (lin g (rep p))
  rw [h] at hz
  let q : ProjLine K := if p = none then some 0 else none
  have hq : p ≠ q := by cases p <;> simp [q]
  have he := bracket_lin g (rep p) (rep q)
  rw [← hz] at he
  exact mul_ne_zero g.det_ne (bracket_ne hq) (by simpa only [bracket, scale, delta, zero_mul, sub_zero] using he.symm)

private theorem act_mul (g h : Mobius K) (p : ProjLine K) :
    mobiusAct (mobiusMul g h) p = mobiusAct g (mobiusAct h p) := by
  simp only [act_project]
  have he (x : K × K) : lin (mobiusMul g h) x = lin g (lin h x) := by
    apply Prod.ext <;> simp [lin, mobiusMul] <;> ring
  rw [he, ← scale_project (lin h (rep p))]
  have hs (c : K) (x : K × K) : lin g (scale c x) = scale c (lin g x) := by
    apply Prod.ext <;> simp [lin, scale] <;> ring
  rw [hs, project_scale _ (lin_rep_factor_ne h p)]
  rw [scale_project]

private def invMob (g : Mobius K) : Mobius K :=
  ⟨g.d, -g.b, -g.c, g.a, by
    convert g.det_ne using 1
    ring⟩

private theorem act_inv (g : Mobius K) (p : ProjLine K) :
    mobiusAct (invMob g) (mobiusAct g p) = p := by
  rw [← act_mul, act_project]
  have he : lin (mobiusMul (invMob g) g) (rep p) = scale (delta g) (rep p) := by
    apply Prod.ext <;> simp [lin, scale, delta, invMob, mobiusMul] <;> ring
  rw [he, project_scale (delta g) (show delta g ≠ 0 from g.det_ne)]
  cases p <;> simp [project, rep]

private theorem act_inv_right (g : Mobius K) (p : ProjLine K) :
    mobiusAct g (mobiusAct (invMob g) p) = p := by
  simpa [invMob] using act_inv (invMob g) p

private theorem act_injective (g : Mobius K) : Injective (mobiusAct g) :=
  fun _ _ h => by simpa only [act_inv] using congrArg (mobiusAct (invMob g)) h

private def normalize (p0 p1 p2 : ProjLine K)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) : Mobius K :=
  let u := rep p0
  let v := rep p1
  let w := rep p2
  let s := bracket v w
  let t := bracket v u
  ⟨u.2 * s, -(u.1 * s), w.2 * t, -(w.1 * t), by
    have h10 := bracket_ne (Ne.symm h01)
    have hd : (u.2 * s) * -(w.1 * t) - -(u.1 * s) * (w.2 * t) =
        bracket u w * s * t := by simp [bracket]; ring
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (bracket_ne h02) (bracket_ne h12)) h10⟩

private theorem act_normalize (p0 p1 p2 : ProjLine K)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    let g := normalize p0 p1 p2 h01 h02 h12
    mobiusAct g p0 = some 0 ∧ mobiusAct g p1 = some 1 ∧ mobiusAct g p2 = none := by
  let g := normalize p0 p1 p2 h01 h02 h12
  have hl (p : ProjLine K) : lin g (rep p) =
      (bracket (rep p) (rep p0) * bracket (rep p1) (rep p2),
        bracket (rep p) (rep p2) * bracket (rep p1) (rep p0)) := by
    apply Prod.ext <;> simp [g, normalize, lin, bracket] <;> ring
  have hb (x : K × K) : bracket x x = 0 := by simp [bracket, mul_comm]
  change mobiusAct g p0 = _ ∧ mobiusAct g p1 = _ ∧ mobiusAct g p2 = _
  simp only [act_project, hl, project, hb, zero_mul, if_pos]
  have h0 := mul_ne_zero (bracket_ne h02) (bracket_ne h01.symm)
  have h1 := mul_ne_zero (bracket_ne h12) (bracket_ne h01.symm)
  simp [h0, h1, mul_comm (bracket (rep p1) (rep p0))]

private theorem standard_fix (g : Mobius K)
    (h0 : mobiusAct g (some 0) = some 0)
    (h1 : mobiusAct g (some 1) = some 1)
    (hi : mobiusAct g none = none) :
    g.c = 0 ∧ g.b = 0 ∧ g.a = g.d ∧ g.d ≠ 0 := by
  have hc : g.c = 0 := by simpa [mobiusAct] using hi
  have hd : g.d ≠ 0 := by
    intro he
    exact g.det_ne (by simp [hc,he])
  have hb : g.b = 0 := by simpa [mobiusAct, hc, hd] using h0
  have ha : g.a = g.d := by
    have he : g.a / g.d = 1 := by simpa [mobiusAct, hc, hd, hb] using h1
    exact (div_eq_one_iff_eq hd).1 he
  exact ⟨hc,hb,ha,hd⟩

private theorem standard_fix_all (g : Mobius K)
    (h0 : mobiusAct g (some 0) = some 0)
    (h1 : mobiusAct g (some 1) = some 1)
    (hi : mobiusAct g none = none) : ∀ p, mobiusAct g p = p := by
  obtain ⟨hc,hb,ha,hd⟩ := standard_fix g h0 h1 hi
  intro p
  cases p <;> simp [mobiusAct, hc, hb, ha, hd, mul_div_cancel_left₀]

private theorem fix_three (g : Mobius K) {p0 p1 p2 : ProjLine K}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0 : mobiusAct g p0 = p0) (h1 : mobiusAct g p1 = p1) (h2 : mobiusAct g p2 = p2) :
    ∀ p, mobiusAct g p = p := by
  let a := normalize p0 p1 p2 h01 h02 h12
  obtain ⟨ha,hb,hc⟩ := act_normalize p0 p1 p2 h01 h02 h12
  change mobiusAct a p0 = _ at ha
  change mobiusAct a p1 = _ at hb
  change mobiusAct a p2 = _ at hc
  have hx := standard_fix_all (mobiusMul a (mobiusMul g (invMob a)))
    (by rw [act_mul, act_mul, ← ha, act_inv, h0])
    (by rw [act_mul, act_mul, ← hb, act_inv, h1])
    (by rw [act_mul, act_mul, ← hc, act_inv, h2])
  intro p
  have he := hx (mobiusAct a p)
  rw [act_mul, act_mul, act_inv] at he
  exact act_injective a he

private theorem equiv_of_actions (g h : Mobius K)
    (he : ∀ p, mobiusAct g p = mobiusAct h p) : MobiusEquiv g h := by
  let f := mobiusMul h (invMob g)
  have hf (p) : mobiusAct f p = p := by
    rw [show f = mobiusMul h (invMob g) from rfl, act_mul, ← he, act_inv_right]
  obtain ⟨hc,hb,ha,hd⟩ := standard_fix f (hf _) (hf _) (hf _)
  have e1 : f.a * g.a + f.b * g.c = delta g * h.a := by
    simp [f, mobiusMul, invMob, delta]; ring
  have e2 : f.a * g.b + f.b * g.d = delta g * h.b := by
    simp [f, mobiusMul, invMob, delta]; ring
  have e3 : f.c * g.a + f.d * g.c = delta g * h.c := by
    simp [f, mobiusMul, invMob, delta]; ring
  have e4 : f.c * g.b + f.d * g.d = delta g * h.d := by
    simp [f, mobiusMul, invMob, delta]; ring
  refine ⟨f.d / delta g, div_ne_zero hd g.det_ne, ?_, ?_, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div] <;> apply (eq_div_iff (show delta g ≠ 0 from g.det_ne)).2
  all_goals first | simpa [ha,hb,hc,mul_comm] using e1.symm |
    simpa [ha,hb,hc,mul_comm] using e2.symm |
    simpa [ha,hb,hc,mul_comm] using e3.symm |
    simpa [ha,hb,hc,mul_comm] using e4.symm

private theorem same_three (g h : Mobius K) {p0 p1 p2 : ProjLine K}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0 : mobiusAct g p0 = mobiusAct h p0)
    (h1 : mobiusAct g p1 = mobiusAct h p1)
    (h2 : mobiusAct g p2 = mobiusAct h p2) :
    ∀ p, mobiusAct g p = mobiusAct h p := by
  have hfix := fix_three (mobiusMul (invMob h) g) h01 h02 h12
    (by rw [act_mul, h0, act_inv]) (by rw [act_mul, h1, act_inv])
    (by rw [act_mul, h2, act_inv])
  intro p
  have hh := hfix p
  rw [act_mul] at hh
  simpa only [act_inv_right] using congrArg (mobiusAct h) hh

private theorem triple (p0 p1 p2 q0 q1 q2 : ProjLine K)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (k01 : q0 ≠ q1) (k02 : q0 ≠ q2) (k12 : q1 ≠ q2) :
    ∃ g : Mobius K,
      mobiusAct g p0 = q0 ∧ mobiusAct g p1 = q1 ∧ mobiusAct g p2 = q2 ∧
      ∀ h : Mobius K,
        mobiusAct h p0 = q0 → mobiusAct h p1 = q1 → mobiusAct h p2 = q2 →
        MobiusEquiv g h := by
  let a := normalize p0 p1 p2 h01 h02 h12
  let b := normalize q0 q1 q2 k01 k02 k12
  let g := mobiusMul (invMob b) a
  obtain ⟨a0,a1,a2⟩ := act_normalize p0 p1 p2 h01 h02 h12
  obtain ⟨b0,b1,b2⟩ := act_normalize q0 q1 q2 k01 k02 k12
  change mobiusAct a p0 = _ at a0
  change mobiusAct a p1 = _ at a1
  change mobiusAct a p2 = _ at a2
  change mobiusAct b q0 = _ at b0
  change mobiusAct b q1 = _ at b1
  change mobiusAct b q2 = _ at b2
  have h0 : mobiusAct g p0 = q0 := by rw [show g = mobiusMul (invMob b) a from rfl,act_mul,a0,← b0,act_inv]
  have h1 : mobiusAct g p1 = q1 := by rw [show g = mobiusMul (invMob b) a from rfl,act_mul,a1,← b1,act_inv]
  have h2 : mobiusAct g p2 = q2 := by rw [show g = mobiusMul (invMob b) a from rfl,act_mul,a2,← b2,act_inv]
  exact ⟨g,h0,h1,h2,fun h e0 e1 e2 =>
    equiv_of_actions g h (same_three g h h01 h02 h12 (h0.trans e0.symm)
      (h1.trans e1.symm) (h2.trans e2.symm))⟩

end OMA.Proof485321


namespace OMA.Proof485321

private theorem card_filter_range {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    (List.finRange m).countP (fun i => decide (P i)) = Fintype.card {i // P i} := by
  have hf : (List.finRange m).toFinset = Finset.univ := by ext; simp
  rw [Fintype.card_subtype, ← hf, List.filter_toFinset, List.countP_eq_length_filter,
    List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]

private theorem three_of_card (A : Type*) [Fintype A] (h : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  let f := (Fintype.equivFin A).symm
  exact ⟨f ⟨0,by omega⟩, f ⟨1,by omega⟩, f ⟨2,by omega⟩,
    fun he => by have := congrArg Fin.val (f.injective he); simp at this,
    fun he => by have := congrArg Fin.val (f.injective he); simp at this,
    fun he => by have := congrArg Fin.val (f.injective he); simp at this⟩

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

private theorem three_fixed (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n))
    (h : InSmoothIsotropy p σ)
    (hf : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = i ∧ σ j = j ∧ σ k = k) :
    σ = Equiv.refl (Fin n) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := hf
  have hfix := fix_three g (p.inj.ne hij) (p.inj.ne hik) (p.inj.ne hjk)
    (by rw [hg,hi]) (by rw [hg,hj]) (by rw [hg,hk])
  exact Equiv.ext (fun a => p.inj ((hg a).symm.trans (hfix (p.pts a))))

private theorem no_swap (hn : 5 ≤ n) (p : SmoothConfig K n) (i j : Fin n) (hij : i ≠ j) :
    ¬ InSmoothIsotropy p (Equiv.swap i j) := by
  intro h
  let A := {a : Fin n // a ≠ i ∧ a ≠ j}
  have hsum := Fintype.card_congr (Equiv.sumCompl (fun a : Fin n => a ≠ i ∧ a ≠ j))
  rw [Fintype.card_sum, Fintype.card_fin] at hsum
  have hle : Fintype.card {a : Fin n // ¬ (a ≠ i ∧ a ≠ j)} ≤ 2 := by
    apply Fintype.card_le_of_injective (fun a : {a : Fin n // ¬ (a ≠ i ∧ a ≠ j)} =>
      if a.val = i then (0 : Fin 2) else 1)
    intro a b hab
    have prop (x : {a : Fin n // ¬ (a ≠ i ∧ a ≠ j)}) : x.val = i ∨ x.val = j := by
      by_contra h
      push_neg at h
      exact x.property h
    apply Subtype.ext
    rcases prop a with ha | ha <;> rcases prop b with hb | hb <;>
      simp [ha,hb,hij.symm] at hab ⊢
  obtain ⟨a,b,c,hab,hac,hbc⟩ := three_of_card A (by change 3 ≤ Fintype.card {a : Fin n // a ≠ i ∧ a ≠ j}; omega)
  have he := three_fixed p _ h
    ⟨a,b,c,fun h => hab (Subtype.ext h),fun h => hac (Subtype.ext h),fun h => hbc (Subtype.ext h),
      Equiv.swap_apply_of_ne_of_ne a.property.1 a.property.2,
      Equiv.swap_apply_of_ne_of_ne b.property.1 b.property.2,
      Equiv.swap_apply_of_ne_of_ne c.property.1 c.property.2⟩
  exact hij (by simpa using (congrArg (fun σ : Equiv.Perm (Fin n) => σ i) he).symm)

private theorem count_fixed (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n))
    (h : InSmoothIsotropy p σ) (hne : σ ≠ Equiv.refl _) :
    (List.finRange n).countP (fun i => decide (σ i = i)) ≤ 2 := by
  rw [card_filter_range]
  by_contra hn
  obtain ⟨a,b,c,hab,hac,hbc⟩ := three_of_card {i : Fin n // σ i = i} (by omega)
  exact hne (three_fixed p σ h
    ⟨a,b,c,fun h => hab (Subtype.ext h),fun h => hac (Subtype.ext h),fun h => hbc (Subtype.ext h),
      a.property,b.property,c.property⟩)

private theorem count_family (p : SmoothConfig K n) (H : List (Equiv.Perm (Fin n)))
    (hnd : H.Nodup) (h : ∀ σ ∈ H, InSmoothIsotropy p σ) :
    (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).foldr
      (fun σ acc => (List.finRange n).countP (fun i => decide (σ i = i)) + acc) 0 ≤
    2 * (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).length := by
  generalize hL : H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i))) = L
  have hg (σ) (hs : σ ∈ L) : (List.finRange n).countP (fun i => decide (σ i = i)) ≤ 2 := by
    rw [← hL, List.mem_filter] at hs
    apply count_fixed p σ (h σ hs.1)
    intro he
    simp [he] at hs
  clear hL h hnd H
  induction L with
  | nil => simp
  | cons σ L ih =>
    have hσ := hg σ (by simp)
    have hL := ih (fun τ hτ => hg τ (by simp [hτ]))
    simp only [List.foldr_cons,List.length_cons]
    omega

omit [DecidableEq K] in
private theorem valence (C : StableCurve K n) (hn : 3 ≤ n) :
    (List.finRange (C.numEdges + 1)).foldr (fun v acc => (compValence C v - 3) + acc) 0 +
      C.numEdges = n - 3 := by
  have sum_count {a b : ℕ} (f : Fin a → Fin b) :
      ∑ j : Fin b, (List.finRange a).countP (fun i => decide (f i = j)) = a := by
    simp only [card_filter_range, Fintype.card_subtype]
    simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ : Finset (Fin b)) f
  have hs : ∑ v, compValence C v = n + C.numEdges + C.numEdges := by
    simp only [compValence, Finset.sum_add_distrib, sum_count]
  have hss : ∑ v, (compValence C v - 3 + 3) = n + C.numEdges + C.numEdges := by
    convert hs using 1
    apply Finset.sum_congr rfl
    intro v _
    exact Nat.sub_add_cancel (C.stable v)
  rw [Finset.sum_add_distrib] at hss
  simp at hss
  have hf (f : Fin (C.numEdges + 1) → ℕ) :
      (List.finRange (C.numEdges + 1)).foldr (fun v acc => f v + acc) 0 = ∑ v, f v := by
    rw [← List.foldr_map, ← List.sum_eq_foldr, ← List.sum_toFinset _ (List.nodup_finRange _)]
    congr
    ext
    simp
  rw [hf]
  omega

private abbrev Flag (C : StableCurve K n) := Fin n ⊕ (Fin C.numEdges ⊕ Fin C.numEdges)

private def flagVertex (C : StableCurve K n) : Flag C → Fin (C.numEdges + 1)
  | .inl i => C.markVert i
  | .inr (.inl e) => C.end0 e
  | .inr (.inr e) => C.end1 e

private def flagPoint (C : StableCurve K n) : Flag C → ProjLine K
  | .inl i => C.markPos i
  | .inr (.inl e) => C.nodePos0 e
  | .inr (.inr e) => C.nodePos1 e

private theorem flag_inj (C : StableCurve K n) {v : Fin (C.numEdges + 1)} :
    Injective (fun x : {a : Flag C // flagVertex C a = v} => flagPoint C x.val) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  apply Subtype.ext
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (C.mark_disj i j (ha.trans hb.symm) h)
    | inr b =>
      cases b with
      | inl e => exact (C.mark_node0_disj i e (ha.trans hb.symm) h).elim
      | inr e => exact (C.mark_node1_disj i e (ha.trans hb.symm) h).elim
  | inr a =>
    cases a with
    | inl e =>
      cases b with
      | inl j => exact (C.mark_node0_disj j e (hb.trans ha.symm) h.symm).elim
      | inr b =>
        cases b with
        | inl f => exact congrArg (fun x => Sum.inr (Sum.inl x)) (C.node0_disj e f (ha.trans hb.symm) h)
        | inr f => exact (C.node01_disj e f (ha.trans hb.symm) h).elim
    | inr e =>
      cases b with
      | inl j => exact (C.mark_node1_disj j e (hb.trans ha.symm) h.symm).elim
      | inr b =>
        cases b with
        | inl f => exact (C.node01_disj f e (hb.trans ha.symm) h.symm).elim
        | inr f => exact congrArg (fun x => Sum.inr (Sum.inr x)) (C.node1_disj e f (ha.trans hb.symm) h)

private theorem flag_card (C : StableCurve K n) (v : Fin (C.numEdges + 1)) :
    Fintype.card {a : Flag C // flagVertex C a = v} = compValence C v := by
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have he := Fintype.card_congr (Equiv.subtypeSum (p := fun x : Fin C.numEdges ⊕ Fin C.numEdges => flagVertex C (.inr x) = v))
  rw [he, Fintype.card_sum]
  simp only [compValence, flagVertex, card_filter_range, add_assoc]
  rfl

private def flagPush {C : StableCurve K n} (φ : StableCurveAut C) : Flag C → Flag C
  | .inl i => .inl (φ.perm i)
  | .inr (.inl e) => .inr (if φ.edgeFlip e then .inr (φ.edgePerm e) else .inl (φ.edgePerm e))
  | .inr (.inr e) => .inr (if φ.edgeFlip e then .inl (φ.edgePerm e) else .inr (φ.edgePerm e))

private theorem flagPush_compat {C : StableCurve K n} (φ : StableCurveAut C) (a : Flag C) :
    mobiusAct (φ.compMap (flagVertex C a)) (flagPoint C a) = flagPoint C (flagPush φ a) := by
  rcases a with i | (e|e)
  · exact φ.mark_pos_compat i
  all_goals
    have h := φ.edge_compat e
    cases he : φ.edgeFlip e <;> simp [flagVertex,flagPoint,flagPush,he] at h ⊢ <;> tauto

private theorem stable_faithful (C : StableCurve K n) (φ ψ : StableCurveAut C)
    (hp : φ.perm = ψ.perm) : StableCurveAutEquiv φ ψ := by
  have hv := aut_verts φ ψ hp
  obtain ⟨he,hf⟩ := aut_edges φ ψ hv
  refine ⟨hp,hv,he,hf,fun v => ?_⟩
  obtain ⟨a,b,c,hab,hac,hbc⟩ := three_of_card {x : Flag C // flagVertex C x = v}
    (by rw [flag_card]; exact C.stable v)
  have hpoint (a : {x : Flag C // flagVertex C x = v}) :
      mobiusAct (φ.compMap v) (flagPoint C a.val) = mobiusAct (ψ.compMap v) (flagPoint C a.val) := by
    have heq : v = flagVertex C a.val := a.property.symm
    conv_lhs => arg 1; arg 2; rw [heq]
    conv_rhs => arg 1; arg 2; rw [heq]
    rw [flagPush_compat, flagPush_compat]
    congr 1
    rcases a.val with i | (e|e) <;> simp [flagPush,hp,he,hf]
  exact equiv_of_actions _ _ (same_three _ _ ((flag_inj C).ne hab) ((flag_inj C).ne hac)
    ((flag_inj C).ne hbc) (hpoint a) (hpoint b) (hpoint c))

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K]

private def B (p q : ProjLine K) : K := bracket (rep p) (rep q)

private theorem B_neg (p q : ProjLine K) : B q p = - B p q := by
  simp [B,bracket]
  ring

private theorem B_map (g : Mobius K) (p q : ProjLine K) :
    (factor (lin g (rep p)) * factor (lin g (rep q))) *
      B (mobiusAct g p) (mobiusAct g q) = delta g * B p q := by
  have hs (a b : K) (x y : K × K) :
      bracket (scale a x) (scale b y) = (a*b) * bracket x y := by
    simp [bracket,scale]
    ring
  simp only [B,act_project]
  rw [← hs, scale_project, scale_project, bracket_lin]

private def cr (a b c d : ProjLine K) : K := B d a * B b c / (B d c * B b a)

private theorem cr_act (g : Mobius K) (a b c d : ProjLine K) :
    cr (mobiusAct g a) (mobiusAct g b) (mobiusAct g c) (mobiusAct g d) = cr a b c d := by
  have h (p q : ProjLine K) : B (mobiusAct g p) (mobiusAct g q) =
      delta g * B p q / (factor (lin g (rep p)) * factor (lin g (rep q))) := by
    apply (eq_div_iff (mul_ne_zero (lin_rep_factor_ne g p) (lin_rep_factor_ne g q))).2
    rw [mul_comm]
    exact B_map g p q
  simp only [cr, h]
  rw [div_mul_div_comm, div_mul_div_comm]
  have hs : (factor (lin g (rep d)) * factor (lin g (rep a))) *
      (factor (lin g (rep b)) * factor (lin g (rep c))) =
      (factor (lin g (rep d)) * factor (lin g (rep c))) *
      (factor (lin g (rep b)) * factor (lin g (rep a))) := by ring
  rw [hs, div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero (lin_rep_factor_ne g d) (lin_rep_factor_ne g c))
      (mul_ne_zero (lin_rep_factor_ne g b) (lin_rep_factor_ne g a)))]
  have hd : delta g * delta g ≠ 0 := mul_ne_zero g.det_ne g.det_ne
  rw [show delta g * B d a * (delta g * B b c) = (delta g * delta g) * (B d a * B b c) by ring,
      show delta g * B d c * (delta g * B b a) = (delta g * delta g) * (B d c * B b a) by ring,
      mul_div_mul_left _ _ hd]

private theorem cr_cross (p : SmoothConfig K 4) :
    crossRatio p = cr (p.pts 0) (p.pts 1) (p.pts 2) (p.pts 3) := by
  have h (i j : Fin 4) (hij : i ≠ j) : p.pts i ≠ p.pts j := p.inj.ne hij
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  unfold crossRatio
  cases h0 : p.pts 0 <;> cases h1 : p.pts 1 <;> cases h2 : p.pts 2 <;> cases h3 : p.pts 3 <;>
    simp_all [cr, B, bracket, rep] <;> field_simp (disch := simp_all [sub_ne_zero,ne_comm]) <;> ring

private theorem cr_klein1 (a b c d : ProjLine K) : cr b a d c = cr a b c d := by
  unfold cr
  rw [B_neg c d, B_neg a b, B_neg c b, B_neg a d]
  congr 1 <;> ring

private theorem cr_klein2 (a b c d : ProjLine K) : cr c d a b = cr a b c d := by
  unfold cr
  congr 1 <;> ring

private theorem cr_klein3 (a b c d : ProjLine K) : cr d c b a = cr a b c d := by
  unfold cr
  rw [B_neg a d, B_neg c b, B_neg a b, B_neg c d]
  congr 1 <;> ring

private theorem cr_norm (z : K) : cr (some 0) (some 1) (none : ProjLine K) (some z) = z := by
  simp [cr,B,bracket,rep]

private theorem cr_inj_fourth {a b c : ProjLine K} (h01 : a ≠ b) (h02 : a ≠ c) (h12 : b ≠ c)
    {x y : ProjLine K} (hx : x ≠ c) (hy : y ≠ c) (he : cr a b c x = cr a b c y) : x = y := by
  let g := normalize a b c h01 h02 h12
  obtain ⟨ha,hb,hc⟩ := act_normalize a b c h01 h02 h12
  change mobiusAct g a = _ at ha
  change mobiusAct g b = _ at hb
  change mobiusAct g c = _ at hc
  have hnx : mobiusAct g x ≠ none := fun h => hx (act_injective g (h.trans hc.symm))
  have hny : mobiusAct g y ≠ none := fun h => hy (act_injective g (h.trans hc.symm))
  have hh := (cr_act g a b c x).trans (he.trans (cr_act g a b c y).symm)
  rw [ha,hb,hc] at hh
  apply act_injective g
  cases h₁ : mobiusAct g x <;> cases h₂ : mobiusAct g y <;> simp_all [cr_norm]

private def reindex4 (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) : SmoothConfig K 4 :=
  ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩

private theorem klein_cross (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (h : σ ∈ kleinV4) :
    crossRatio (reindex4 p σ) = crossRatio p := by
  rw [cr_cross, cr_cross]
  simp only [kleinV4,List.mem_cons,List.mem_nil_iff,false_or,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact cr_klein1 _ _ _ _
  · exact cr_klein2 _ _ _ _
  · exact cr_klein3 _ _ _ _

private theorem map_four (p q : SmoothConfig K 4) (h : crossRatio p = crossRatio q) :
    ∃ g : Mobius K, ∀ i : Fin 4, mobiusAct g (p.pts i) = q.pts i := by
  have ne (s : SmoothConfig K 4) (i j : Fin 4) (h : i ≠ j) := s.inj.ne h
  obtain ⟨g,h0,h1,h2,_⟩ := triple (p.pts 0) (p.pts 1) (p.pts 2) (q.pts 0) (q.pts 1) (q.pts 2)
    (ne p 0 1 (by decide)) (ne p 0 2 (by decide)) (ne p 1 2 (by decide))
    (ne q 0 1 (by decide)) (ne q 0 2 (by decide)) (ne q 1 2 (by decide))
  have hcr := cr_act g (p.pts 0) (p.pts 1) (p.pts 2) (p.pts 3)
  rw [h0,h1,h2,← cr_cross p,h,cr_cross] at hcr
  have h3 := cr_inj_fourth (ne q 0 1 (by decide)) (ne q 0 2 (by decide)) (ne q 1 2 (by decide))
    (fun he => ne p 3 2 (by decide) (act_injective g (he.trans h2.symm))) (ne q 3 2 (by decide)) hcr
  exact ⟨g,fun i => by fin_cases i <;> assumption⟩

private def num4 {A : Type*} [Ring A] (x : Fin 4 → A) := (x 3 - x 0) * (x 1 - x 2)
private def den4 {A : Type*} [Ring A] (x : Fin 4 → A) := (x 3 - x 2) * (x 1 - x 0)

private theorem generic_points {n : ℕ} (hK : HasCharZero K) :
    ∃ x : Fin n → K, Injective x ∧
      ∀ a b : Fin 4 → Fin n, Injective a → Injective b → (∀ i, b 0 ≠ a i) →
        num4 (x ∘ a) * den4 (x ∘ b) ≠ num4 (x ∘ b) * den4 (x ∘ a) := by
  classical
  have hc (a b : ℕ) (hle : a ≤ b) (h : (a : K) = (b : K)) : a = b := by
    by_contra hn
    apply hK (b-a) (by omega)
    rw [Nat.cast_sub hle,h,sub_self]
  letI : CharZero K := ⟨fun a b h => (le_total a b).elim (fun hle => hc a b hle h)
    (fun hle => (hc b a hle h.symm).symm)⟩
  letI : Infinite K := Infinite.of_injective (fun k : ℕ => (k : K)) Nat.cast_injective
  let X : Fin n → MvPolynomial (Fin n) K := MvPolynomial.X
  let D := fun ij : Fin n × Fin n => if ij.1 = ij.2 then 1 else X ij.1 - X ij.2
  let C := fun ab : (Fin 4 → Fin n) × (Fin 4 → Fin n) =>
    if Injective ab.1 ∧ Injective ab.2 ∧ (∀ i, ab.2 0 ≠ ab.1 i)
    then num4 (X ∘ ab.1) * den4 (X ∘ ab.2) - num4 (X ∘ ab.2) * den4 (X ∘ ab.1)
    else 1
  have hD (ij) : D ij ≠ 0 := by
    by_cases h : ij.1 = ij.2
    · simp [D,h]
    · intro he
      have hh := congrArg (MvPolynomial.eval (fun i : Fin n => (i.val : K))) he
      simp only [D,if_neg h,map_sub,X,MvPolynomial.eval_X,map_zero,sub_eq_zero,Nat.cast_inj] at hh
      exact h (Fin.ext hh)
  have hC (ab) : C ab ≠ 0 := by
    let a := ab.1
    let b := ab.2
    by_cases h : Injective a ∧ Injective b ∧ (∀ i, b 0 ≠ a i)
    · obtain ⟨ha,hb,hba⟩ := h
      let x (i : Fin n) : K := if i = b 0 then (b 3).val else i.val
      have sa (i) : x (a i) = (a i).val := if_neg (Ne.symm (hba i))
      have sb0 : x (b 0) = (b 3).val := if_pos rfl
      have sb (i : Fin 4) (hi : i ≠ 0) : x (b i) = (b i).val := if_neg (hb.ne hi)
      have nz (f : Fin 4 → Fin n) (hf : Injective f) (i j : Fin 4) (hij : i ≠ j) :
          ((f i).val : K) - (f j).val ≠ 0 := by
        simp [sub_eq_zero, ← Fin.ext_iff, hf.ne hij]
      have n31 : ((b 3).val : K) - (b 2).val ≠ 0 := nz b hb 3 2 (by decide)
      have n13 : ((b 1).val : K) - (b 3).val ≠ 0 := nz b hb 1 3 (by decide)
      intro he
      have hh := congrArg (MvPolynomial.eval x) he
      simp only [C,if_pos (show Injective ab.1 ∧ Injective ab.2 ∧ (∀ i, ab.2 0 ≠ ab.1 i) from ⟨ha,hb,hba⟩),
        num4,den4,Function.comp_apply,map_mul,map_sub,map_zero,X,MvPolynomial.eval_X] at hh
      change num4 (x ∘ a) * den4 (x ∘ b) - num4 (x ∘ b) * den4 (x ∘ a) = 0 at hh
      simp only [num4,den4,Function.comp_apply,sa,sb0,sb 1 (by decide),sb 2 (by decide),sb 3 (by decide),
        sub_self,zero_mul,sub_zero] at hh
      exact mul_ne_zero (mul_ne_zero (nz a ha 3 0 (by decide)) (nz a ha 1 2 (by decide)))
        (mul_ne_zero n31 n13) hh
    · simp [C,show ¬ (Injective ab.1 ∧ Injective ab.2 ∧ (∀ i, ab.2 0 ≠ ab.1 i)) from h]
  let P := (∏ ij, D ij) * ∏ ab, C ab
  have hP : P ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => hD i))
    (Finset.prod_ne_zero_iff.2 (fun i _ => hC i))
  obtain ⟨x,hx⟩ : ∃ x : Fin n → K, MvPolynomial.eval x P ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hP (MvPolynomial.funext (by simpa using hn))
  have hpD : (∏ ij, MvPolynomial.eval x (D ij)) ≠ 0 := by
    intro h
    apply hx
    simp [P,h]
  have hpC : (∏ ab, MvPolynomial.eval x (C ab)) ≠ 0 := by
    intro h
    apply hx
    simp [P,h]
  refine ⟨x,fun i j he => ?_, fun a b ha hb hab => ?_⟩
  · by_contra hne
    have h := Finset.prod_ne_zero_iff.1 hpD (i,j) (Finset.mem_univ _)
    simp only [D,if_neg hne,map_sub,X,MvPolynomial.eval_X,he,sub_self,ne_eq,not_true_eq_false] at h
  · have h := Finset.prod_ne_zero_iff.1 hpC (a,b) (Finset.mem_univ _)
    simp only [C, Prod.fst, Prod.snd, if_pos (show Injective a ∧ Injective b ∧ (∀ i, b 0 ≠ a i) from ⟨ha,hb,hab⟩), num4,den4,Function.comp_apply,
      map_sub,map_mul,X,MvPolynomial.eval_X,sub_eq_zero] at h ⊢
    exact sub_ne_zero.mp h

private theorem generic_asymmetric (hK : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : SmoothConfig K n, ∀ σ : Equiv.Perm (Fin n),
      InSmoothIsotropy p σ → σ = Equiv.refl (Fin n) := by
  classical
  obtain ⟨x,hx,hcr⟩ := generic_points (n := n) hK
  refine ⟨⟨fun i => some (x i),fun _ _ h => hx (Option.some.inj h)⟩,fun σ ⟨g,hg⟩ => ?_⟩
  apply Equiv.ext
  intro i
  change σ i = i
  by_contra hi
  let T := {j : Fin n // j ≠ i ∧ j ≠ σ i}
  have hcard : 3 ≤ Fintype.card T := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun j : Fin n => j ≠ i ∧ j ≠ σ i))
    rw [Fintype.card_sum,Fintype.card_fin] at hsum
    have hle : Fintype.card {j : Fin n // ¬ (j ≠ i ∧ j ≠ σ i)} ≤ 2 := by
      apply Fintype.card_le_of_injective (fun j : {j : Fin n // ¬ (j ≠ i ∧ j ≠ σ i)} =>
        if j.val = i then (0 : Fin 2) else 1)
      intro u v huv
      have prop (z : {j : Fin n // ¬ (j ≠ i ∧ j ≠ σ i)}) : z.val = i ∨ z.val = σ i := by
        by_contra h
        push_neg at h
        exact z.property h
      apply Subtype.ext
      rcases prop u with hu | hu <;> rcases prop v with hv | hv <;> simp [hu,hv,hi] at huv ⊢
    change 3 ≤ Fintype.card {j : Fin n // j ≠ i ∧ j ≠ σ i}
    omega
  obtain ⟨j,k,l,hjk,hjl,hkl⟩ := three_of_card T hcard
  let a : Fin 4 → Fin n := ![i,j.val,k.val,l.val]
  let b : Fin 4 → Fin n := σ ∘ a
  have ajk : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
  have ajl : j.val ≠ l.val := fun h => hjl (Subtype.ext h)
  have akl : k.val ≠ l.val := fun h => hkl (Subtype.ext h)
  have ha : Injective a := by
    intro u v hu
    fin_cases u <;> fin_cases v <;> simp [a] at hu ⊢ <;>
      solve | exact False.elim (ajk hu) | exact False.elim (ajl hu) | exact False.elim (akl hu) |
      exact False.elim (ajk hu.symm) | exact False.elim (ajl hu.symm) | exact False.elim (akl hu.symm) |
      exact False.elim (j.property.1 hu) | exact False.elim (k.property.1 hu) | exact False.elim (l.property.1 hu) |
      exact False.elim (j.property.1 hu.symm) | exact False.elim (k.property.1 hu.symm) | exact False.elim (l.property.1 hu.symm)
  have hb : Injective b := σ.injective.comp ha
  have hba (t : Fin 4) : b 0 ≠ a t := by
    fin_cases t
    · exact hi
    · exact Ne.symm j.property.2
    · exact Ne.symm k.property.2
    · exact Ne.symm l.property.2
  have h := cr_act g (some (x (a 0))) (some (x (a 1))) (some (x (a 2))) (some (x (a 3)))
  change ∀ j, mobiusAct g (some (x j)) = some (x (σ j)) at hg
  simp only [hg] at h
  have hh : num4 (x ∘ b) / den4 (x ∘ b) = num4 (x ∘ a) / den4 (x ∘ a) := by
    simpa [cr,B,bracket,rep,num4,den4,Function.comp_def,b] using h
  have hd (f : Fin 4 → Fin n) (hf : Injective f) : den4 (x ∘ f) ≠ 0 := by
    exact mul_ne_zero (sub_ne_zero.mpr (hx.ne (hf.ne (by decide))))
      (sub_ne_zero.mpr (hx.ne (hf.ne (by decide))))
  exact hcr a b ha hb hba ((div_eq_div_iff (hd _ hb) (hd _ ha)).1 hh).symm

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

private def orient : ProjLine K → K
  | none => -1
  | some _ => 1

private theorem orient_ne (p : ProjLine K) : orient p ≠ 0 := by cases p <;> simp [orient]

private def mf (g : Mobius K) (p : ProjLine K) := factor (lin g (rep p))

private theorem mf_ne (g : Mobius K) (p : ProjLine K) : mf g p ≠ 0 := lin_rep_factor_ne g p

private theorem mf_scale (g : Mobius K) (p : ProjLine K) :
    scale (mf g p) (rep (mobiusAct g p)) = lin g (rep p) := by
  rw [act_project]
  exact scale_project _

private theorem delta_ne (g : Mobius K) : delta g ≠ 0 := g.det_ne

private theorem derivative_formula (g : Mobius K) (p : ProjLine K) :
    mobiusDeriv g p = delta g * orient p / (mf g p ^ 2 * orient (mobiusAct g p)) := by
  cases p with
  | none =>
    by_cases h : g.c = 0 <;> simp [mobiusAct,mobiusDeriv,mf,factor,lin,rep,orient,h,delta,pow_two]
  | some x =>
    by_cases h : g.c * x + g.d = 0
    · have hd : g.d = -(g.c * x) := by linear_combination h
      have hfac : g.a * x + g.b ≠ 0 := by
        simpa [mf,factor,lin,rep,h] using mf_ne g (some x)
      have hdet := delta_ne g
      have he : delta g = -g.c * (g.a * x + g.b) := by simp only [delta,hd]; ring
      simp only [mobiusAct,mobiusDeriv,mf,lin,rep,mul_one,Prod.fst,Prod.snd,factor,h,if_pos,orient,mul_one]
      change -(g.c * g.c) / delta g = delta g / ((g.a*x+g.b)^2 * -1)
      field_simp [hfac,hdet]
      rw [he]
      ring
    · simp [mobiusAct,mobiusDeriv,mf,factor,lin,rep,orient,h,delta,pow_two]

private theorem delta_mul (g h : Mobius K) : delta (mobiusMul g h) = delta g * delta h := by
  simp [delta,mobiusMul]
  ring

private theorem mf_mul (g h : Mobius K) (p : ProjLine K) :
    mf (mobiusMul g h) p = mf h p * mf g (mobiusAct h p) := by
  have hl (x : K × K) : lin (mobiusMul g h) x = lin g (lin h x) := by
    apply Prod.ext <;> simp [lin,mobiusMul] <;> ring
  have hs (c : K) (x : K × K) : lin g (scale c x) = scale c (lin g x) := by
    apply Prod.ext <;> simp [lin,scale] <;> ring
  have hf (c : K) (hc : c ≠ 0) (x : K × K) : factor (scale c x) = c * factor x := by
    simp [factor,scale,hc,mul_ite]
  change factor (lin (mobiusMul g h) (rep p)) = _
  rw [hl, ← mf_scale h p, hs, hf _ (mf_ne h p)]
  rfl

private theorem derivative_mul (g h : Mobius K) (p : ProjLine K) :
    mobiusDeriv (mobiusMul g h) p = mobiusDeriv g (mobiusAct h p) * mobiusDeriv h p := by
  simp only [derivative_formula,delta_mul,mf_mul,act_mul]
  field_simp [mf_ne,orient_ne] <;> ring

private theorem derivative_id (p : ProjLine K) : mobiusDeriv mobiusId p = 1 := by
  cases p <;> simp [mobiusDeriv,mobiusId]

private theorem derivative_equiv (g h : Mobius K) (he : MobiusEquiv g h) (p : ProjLine K) :
    mobiusDeriv g p = mobiusDeriv h p := by
  obtain ⟨t,ht,ha,hb,hc,hd⟩ := he
  have hl (x : K × K) : lin h x = scale t (lin g x) := by
    apply Prod.ext <;> simp [lin,scale,ha,hb,hc,hd] <;> ring
  have hact : mobiusAct h p = mobiusAct g p := by simp only [act_project,hl,project_scale _ ht]
  have hfac : mf h p = t * mf g p := by
    simp [mf,hl,factor,scale,ht,mul_ite]
  have hdet : delta h = t^2 * delta g := by
    simp [delta,ha,hb,hc,hd]
    ring
  rw [derivative_formula,derivative_formula,hact,hfac,hdet]
  field_simp [ht,mf_ne,orient_ne] <;> ring

private def flow (t : K × K × K) (x : K × K) : K × K :=
  (t.2.1 * x.1 + t.1 * x.2, -t.2.2 * x.1)

private theorem eval_flow (t : K × K × K) (p : ProjLine K) :
    pgl2Eval t.1 t.2.1 t.2.2 p = bracket (flow t (rep p)) (rep p) / orient p := by
  cases p <;> simp [pgl2Eval,bracket,flow,rep,orient] <;> ring

private def flowTransport (g : Mobius K) (t : K × K × K) : K × K × K :=
  let A := g.a * t.2.1 - g.b * t.2.2
  let C := g.c * t.2.1 - g.d * t.2.2
  ((-A*g.b + g.a*t.1*g.a) / delta g,
    (A*g.d - g.a*t.1*g.c - (-C*g.b + g.c*t.1*g.a)) / delta g,
    - (C*g.d - g.c*t.1*g.c) / delta g)

private theorem eval_transport (g : Mobius K) (t : K × K × K) (p : ProjLine K) :
    mobiusDeriv g p * pgl2Eval t.1 t.2.1 t.2.2 p =
      let s := flowTransport g t
      pgl2Eval s.1 s.2.1 s.2.2 (mobiusAct g p) := by
  have hl (x : K × K) : bracket (flow (flowTransport g t) (lin g x)) (lin g x) =
      delta g * bracket (flow t x) x := by
    simp only [flow,flowTransport,lin,bracket]
    field_simp [delta_ne]
    simp only [delta]
    ring
  have hs (s : K × K × K) (c : K) (x : K × K) :
      bracket (flow s (scale c x)) (scale c x) = c^2 * bracket (flow s x) x := by
    simp [bracket,flow,scale]
    ring
  have he := hl (rep p)
  rw [← mf_scale g p,hs] at he
  simp only [eval_flow,derivative_formula]
  field_simp [mf_ne,orient_ne]
  linear_combination -he

private theorem flagPush_vert {C : StableCurve K n} (φ : StableCurveAut C) (a : Flag C) :
    flagVertex C (flagPush φ a) = φ.vertPerm (flagVertex C a) := by
  rcases a with i | (e|e)
  · exact φ.mark_vert_compat i
  all_goals
    have h := φ.edge_compat e
    cases he : φ.edgeFlip e <;> simp [flagVertex,flagPush,he] at h ⊢ <;> tauto

private theorem flagPush_surj {C : StableCurve K n} (φ : StableCurveAut C) :
    Surjective (flagPush φ) := by
  rintro (i | (e|e))
  · exact ⟨.inl (φ.perm.symm i),by simp [flagPush]⟩
  · cases h : φ.edgeFlip (φ.edgePerm.symm e)
    · exact ⟨.inr (.inl (φ.edgePerm.symm e)),by simp [flagPush,h]⟩
    · exact ⟨.inr (.inr (φ.edgePerm.symm e)),by simp [flagPush,h]⟩
  · cases h : φ.edgeFlip (φ.edgePerm.symm e)
    · exact ⟨.inr (.inr (φ.edgePerm.symm e)),by simp [flagPush,h]⟩
    · exact ⟨.inr (.inl (φ.edgePerm.symm e)),by simp [flagPush,h]⟩

private def flagVel {C : StableCurve K n} (u : PreTangent K C) : Flag C → K
  | .inl i => u.dMark i
  | .inr (.inl e) => u.dNode0 e
  | .inr (.inr e) => u.dNode1 e

private def flagDeriv {C : StableCurve K n} (φ : StableCurveAut C) (a : Flag C) : K :=
  mobiusDeriv (φ.compMap (flagVertex C a)) (flagPoint C a)

private theorem flagVel_push {C : StableCurve K n} (φ : StableCurveAut C)
    (u : PreTangent K C) (a : Flag C) :
    flagVel (preTangentPush φ u) (flagPush φ a) = flagDeriv φ a * flagVel u a := by
  rcases a with i | (e|e)
  · simp [flagVel,flagPush,flagDeriv,flagVertex,flagPoint,preTangentPush]
  all_goals
    cases he : φ.edgeFlip e <;>
      simp [flagVel,flagPush,flagDeriv,flagVertex,flagPoint,preTangentPush,he]

private theorem gauge_iff_flags {C : StableCurve K n} (u v : PreTangent K C) :
    GaugeEquiv C u v ↔
      ∃ X : Fin (C.numEdges + 1) → K × K × K,
        (∀ a : Flag C, flagVel u a - flagVel v a =
          let t := X (flagVertex C a); pgl2Eval t.1 t.2.1 t.2.2 (flagPoint C a)) ∧
        (∀ e, u.smooth e = v.smooth e) := by
  constructor
  · rintro ⟨X,hm,h0,h1,hs⟩
    refine ⟨X,?_,hs⟩
    rintro (i | (e|e))
    · exact hm i
    · exact h0 e
    · exact h1 e
  · rintro ⟨X,hx,hs⟩
    exact ⟨X,fun i => hx (.inl i),fun e => hx (.inr (.inl e)),fun e => hx (.inr (.inr e)),hs⟩

private theorem gauge_of_flags_eq {C : StableCurve K n} (u v : PreTangent K C)
    (h : ∀ a, flagVel u a = flagVel v a) (hs : ∀ e, u.smooth e = v.smooth e) :
    GaugeEquiv C u v := by
  refine (gauge_iff_flags _ _).2 ⟨fun _ => (0,0,0),fun a => ?_,hs⟩
  rw [h,sub_self]
  cases flagPoint C a <;> simp [pgl2Eval]

private theorem smooth_push {C : StableCurve K n} (φ : StableCurveAut C) (u : PreTangent K C)
    (e : Fin C.numEdges) :
    (preTangentPush φ u).smooth (φ.edgePerm e) =
      flagDeriv φ (.inr (.inl e)) * flagDeriv φ (.inr (.inr e)) * u.smooth e := by
  simp [preTangentPush,flagDeriv,flagVertex,flagPoint]

private theorem flagVel_add {C : StableCurve K n} (u v : PreTangent K C) (a : Flag C) :
    flagVel (preTangentAdd u v) a = flagVel u a + flagVel v a := by
  rcases a with i | (e|e) <;> rfl

private theorem flagVel_smul {C : StableCurve K n} (c : K) (u : PreTangent K C) (a : Flag C) :
    flagVel (preTangentSmul c u) a = c * flagVel u a := by
  rcases a with i | (e|e) <;> rfl

private theorem flagDeriv_comp {C : StableCurve K n} (φ ψ : StableCurveAut C) (a : Flag C) :
    flagDeriv (stableCurveAutComp ψ φ) a = flagDeriv ψ (flagPush φ a) * flagDeriv φ a := by
  simp only [flagDeriv,flagPush_vert, ← flagPush_compat]
  change mobiusDeriv (mobiusMul _ _) _ = _
  apply derivative_mul

private theorem flagPush_comp {C : StableCurve K n} (φ ψ : StableCurveAut C) (a : Flag C) :
    flagPush (stableCurveAutComp ψ φ) a = flagPush ψ (flagPush φ a) := by
  rcases a with i | (e|e)
  · rfl
  all_goals
    cases hp : φ.edgeFlip e <;> cases hq : ψ.edgeFlip (φ.edgePerm e) <;>
      simp [flagPush,stableCurveAutComp, hp,hq]

private theorem tangent_functor (C : StableCurve K n) (φ ψ : StableCurveAut C)
    (u v : PreTangent K C) (c : K) :
    (GaugeEquiv C u v → GaugeEquiv C (preTangentPush φ u) (preTangentPush φ v)) ∧
    GaugeEquiv C (preTangentPush φ (preTangentAdd u v))
      (preTangentAdd (preTangentPush φ u) (preTangentPush φ v)) ∧
    GaugeEquiv C (preTangentPush φ (preTangentSmul c u))
      (preTangentSmul c (preTangentPush φ u)) ∧
    GaugeEquiv C (preTangentPush (stableCurveAutId C) u) u ∧
    GaugeEquiv C (preTangentPush (stableCurveAutComp ψ φ) u)
      (preTangentPush ψ (preTangentPush φ u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hg
    obtain ⟨X,hX,hs⟩ := (gauge_iff_flags _ _).1 hg
    refine (gauge_iff_flags _ _).2 ⟨fun w => flowTransport (φ.compMap (φ.vertPerm.symm w))
      (X (φ.vertPerm.symm w)), ?_, ?_⟩
    · intro a
      obtain ⟨a,rfl⟩ := flagPush_surj φ a
      simp only [flagVel_push,flagPush_vert,Equiv.symm_apply_apply,← mul_sub,hX,flagDeriv,← flagPush_compat]
      exact eval_transport _ _ _
    · intro e
      obtain ⟨e,rfl⟩ := φ.edgePerm.surjective e
      rw [smooth_push,smooth_push,hs]
  · apply gauge_of_flags_eq
    · intro a
      obtain ⟨a,rfl⟩ := flagPush_surj φ a
      simp only [flagVel_push,flagVel_add,mul_add]
    · intro e
      obtain ⟨e,rfl⟩ := φ.edgePerm.surjective e
      simp only [smooth_push,preTangentAdd,mul_add]
  · apply gauge_of_flags_eq
    · intro a
      obtain ⟨a,rfl⟩ := flagPush_surj φ a
      simp only [flagVel_push,flagVel_smul]
      ring
    · intro e
      obtain ⟨e,rfl⟩ := φ.edgePerm.surjective e
      simp only [smooth_push,preTangentSmul]
      ring
  · apply gauge_of_flags_eq
    · intro a
      have h (a : Flag C) : flagPush (stableCurveAutId C) a = a := by
        rcases a with i | (e|e) <;> rfl
      rw [← h a,flagVel_push,h]
      simp [flagDeriv,stableCurveAutId,derivative_id]
    · intro e
      simpa [flagDeriv,stableCurveAutId,derivative_id] using smooth_push (stableCurveAutId C) u e
  · apply gauge_of_flags_eq
    · intro a
      obtain ⟨a,rfl⟩ := flagPush_surj (stableCurveAutComp ψ φ) a
      rw [flagVel_push,flagPush_comp,flagVel_push,flagVel_push,flagDeriv_comp,mul_assoc]
    · intro e
      obtain ⟨e,rfl⟩ := (stableCurveAutComp ψ φ).edgePerm.surjective e
      rw [smooth_push,flagDeriv_comp,flagDeriv_comp]
      change _ = (preTangentPush ψ (preTangentPush φ u)).smooth (ψ.edgePerm (φ.edgePerm e))
      rw [smooth_push,smooth_push]
      cases he : φ.edgeFlip e <;> simp [flagPush,he] <;> ring

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K]

private def sixPts (x : K) : Fin 6 → ProjLine K :=
  ![none,some 0,some 1,some (-1),some x,some (-x)]

private theorem ne_neg_self (h₂ : (2 : K) ≠ 0) {x : K} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  exact mul_ne_zero h₂ hx (by linear_combination h)

private def sixConfig (x : K) (h₂ : (2 : K) ≠ 0)
    (hx : x ≠ 0) (h1 : x ≠ 1) (h_1 : x ≠ -1) : SmoothConfig K 6 :=
  ⟨sixPts x, by
    have h11 := ne_neg_self h₂ (one_ne_zero : (1 : K) ≠ 0)
    have hxx := ne_neg_self h₂ hx
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    have h0m : (0 : K) ≠ -1 := by simp
    have h0x : (0 : K) ≠ -x := by simpa using hx
    have hx1 : (1 : K) ≠ -x := by
      intro h
      exact h_1 (by linear_combination h)
    have hxm : (-1 : K) ≠ -x := by simpa using h1.symm
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [sixPts] at h ⊢ <;>
      first | contradiction | exact (h11 h.symm).elim | exact (hxx h.symm).elim |
      exact (h01 h.symm).elim | exact (h0m h.symm).elim | exact (h0x h.symm).elim |
      exact (hx1 h.symm).elim | exact (hxm h.symm).elim |
      exact (hx h.symm).elim | exact (h1 h.symm).elim | exact (h_1 h.symm).elim⟩

private def smoothAut {n : ℕ} {p : SmoothConfig K n} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) (g : Mobius K)
    (h : ∀ i, mobiusAct g (p.pts i) = p.pts (σ i)) :
    StableCurveAut (smoothAsStable hn p) where
  perm := σ
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := fun _ => g
  mark_vert_compat := fun _ => rfl
  mark_pos_compat := h
  edge_compat := fun e => Fin.elim0 e

private theorem smoothIso_mul {n : ℕ} (p : SmoothConfig K n) {σ τ : Equiv.Perm (Fin n)}
    (hσ : InSmoothIsotropy p σ) (hτ : InSmoothIsotropy p τ) :
    InSmoothIsotropy p (σ.trans τ) := by
  obtain ⟨g,hg⟩ := hσ
  obtain ⟨h,hh⟩ := hτ
  exact ⟨mobiusMul h g,fun i => by rw [act_mul,hg,hh]; rfl⟩

private theorem smoothIso_id {n : ℕ} (p : SmoothConfig K n) : InSmoothIsotropy p (Equiv.refl _) :=
  ⟨mobiusId,fun i => by cases he : p.pts i <;> simp [mobiusId,mobiusAct,he]⟩

private def qA : Equiv.Perm (Fin 6) :=
  ((Equiv.swap 2 4).trans (Equiv.swap 2 3)).trans (Equiv.swap 2 5)

private def qB : Equiv.Perm (Fin 6) :=
  ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 4 5)

private def qStab : Fin 4 → Equiv.Perm (Fin 6) :=
  ![Equiv.refl _,qA,qA.trans qA,(qA.trans qA).trans qA]

private def qOrb : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.refl _, ((qB.trans qA).trans qA).trans qB, qB,
    (qB.trans qA).trans qA, qB.trans qA, ((qB.trans qA).trans qA).trans qA]

set_option maxHeartbeats 1800000 in
private theorem octahedral (h₂ : (2 : K) ≠ 0) (iK : K) (hs : iK * iK = -1) :
    ∃ (p : SmoothConfig K 6) (G : List (Equiv.Perm (Fin 6))),
      G.Nodup ∧ G.length = 24 ∧ ∀ σ ∈ G, InSmoothIsotropy p σ := by
  have h0 : iK ≠ 0 := by
    intro h
    rw [h] at hs
    simpa using hs
  have h1 : iK ≠ 1 := by
    intro h
    apply h₂
    rw [h] at hs
    linear_combination hs
  have hm : iK ≠ -1 := by
    intro h
    apply h₂
    rw [h] at hs
    linear_combination hs
  let p := sixConfig iK h₂ h0 h1 hm
  have hpA : InSmoothIsotropy p qA := by
    let g : Mobius K := ⟨iK,0,0,1,by simpa using h0⟩
    refine ⟨g,fun j => ?_⟩
    have hp (j : Fin 6) : p.pts j = sixPts iK j := rfl
    rw [hp,hp]
    fin_cases j <;> simp [sixPts,qA,Equiv.swap_apply_def,mobiusAct,g,hs,mul_neg]
  have hpB : InSmoothIsotropy p qB := by
    let g : Mobius K := ⟨1,1,1,-1,by
      have h : (1 : K) * -1 - 1 * 1 = -2 := by ring
      rw [h]
      exact neg_ne_zero.mpr h₂⟩
    have hd : iK + -1 ≠ 0 := by simpa [← sub_eq_add_neg,sub_ne_zero] using h1
    have hd' : -iK + -1 ≠ 0 := by
      intro he
      exact hm (by linear_combination -he)
    have hd2 : (-1 : K) + -1 ≠ 0 := by
      rw [show (-1 : K) + -1 = -2 by ring]
      exact neg_ne_zero.2 h₂
    have hpos : (iK + 1) / (iK + -1) = -iK := by
      apply (div_eq_iff hd).2
      linear_combination hs
    have hneg : (-iK + 1) / (-iK + -1) = iK := by
      apply (div_eq_iff hd').2
      linear_combination hs
    refine ⟨g,fun j => ?_⟩
    have hp (j : Fin 6) : p.pts j = sixPts iK j := rfl
    rw [hp,hp]
    fin_cases j <;> simp [sixPts,qB,Equiv.swap_apply_def,mobiusAct,g,hd,hd',hd2,hpos,hneg]
  have hS (j : Fin 4) : InSmoothIsotropy p (qStab j) := by
    fin_cases j
    · exact smoothIso_id p
    · exact hpA
    · exact smoothIso_mul p hpA hpA
    · exact smoothIso_mul p (smoothIso_mul p hpA hpA) hpA
  have hO (j : Fin 6) : InSmoothIsotropy p (qOrb j) := by
    fin_cases j
    · exact smoothIso_id p
    · exact smoothIso_mul p (smoothIso_mul p (smoothIso_mul p hpB hpA) hpA) hpB
    · exact hpB
    · exact smoothIso_mul p (smoothIso_mul p hpB hpA) hpA
    · exact smoothIso_mul p hpB hpA
    · exact smoothIso_mul p (smoothIso_mul p (smoothIso_mul p hpB hpA) hpA) hpA
  let S (ij : Fin 6 × Fin 4) := (qStab ij.2).trans (qOrb ij.1)
  have hOrb : ∀ j : Fin 6, qOrb j 0 = j := by decide
  have hStab : ∀ j : Fin 4, qStab j 0 = 0 := by decide
  have hStabInj : Injective (fun j : Fin 4 => qStab j 2) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  have hSInj : Injective S := by
    intro a b hab
    have hfirst : a.1 = b.1 := by
      simpa [S,hStab,hOrb] using congrArg (fun σ : Equiv.Perm (Fin 6) => σ 0) hab
    have hsecond : a.2 = b.2 := by
      apply hStabInj
      apply (qOrb b.1).injective
      simpa [S,hfirst] using congrArg (fun σ : Equiv.Perm (Fin 6) => σ 2) hab
    exact Prod.ext hfirst hsecond
  let f := (Fintype.equivFin (Fin 6 × Fin 4)).symm
  refine ⟨p,List.ofFn (S ∘ f), List.nodup_ofFn.2 (hSInj.comp f.injective), by simp, ?_⟩
  intro σ h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.1 h
  exact smoothIso_mul p (hS (f j).2) (hO (f j).1)

private def negMob (K : Type*) [Field K] : Mobius K := ⟨-1,0,0,1,by simp⟩

private theorem negMob_deriv (p : ProjLine K) : mobiusDeriv (negMob K) p = -1 := by
  cases p <;> simp [mobiusDeriv,negMob]

private theorem smooth_anti_two (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    ∃ (p : SmoothConfig K 6) (φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 6) p))
      (u1 u2 : PreTangent K (smoothAsStable (by decide : 3 ≤ 6) p)),
      φ.perm = (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5) ∧
      GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
        (preTangentPush φ u1) (preTangentSmul (-1 : K) u1) ∧
      GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
        (preTangentPush φ u2) (preTangentSmul (-1 : K) u2) ∧
      ∀ c1 c2 : K,
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
          (preTangentAdd (preTangentSmul c1 u1) (preTangentSmul c2 u2))
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ → c1 = 0 ∧ c2 = 0 := by
  have hz : (2 : K) ≠ 1 := fun h => one_ne_zero (by linear_combination h)
  have hm : (2 : K) ≠ -1 := fun h => h₃ (by linear_combination h)
  let p := sixConfig (2 : K) h₂ h₂ hz hm
  let σ := (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5)
  let φ := smoothAut (p := p) (by decide : 3 ≤ 6) σ (negMob K) (fun j => by
    change mobiusAct (negMob K) (sixPts 2 j) = sixPts 2 (σ j)
    fin_cases j <;> simp [σ,sixPts,mobiusAct,negMob,Equiv.swap_apply_def])
  let C := smoothAsStable (by decide : 3 ≤ 6) p
  let u (a b : Fin 6) : PreTangent K C :=
    ⟨fun j => if j = a ∨ j = b then 1 else 0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  have hg (a b : Fin 6) (h : ∀ j : Fin 6, (σ.symm j = a ∨ σ.symm j = b) ↔ (j = a ∨ j = b)) :
      GaugeEquiv C (preTangentPush φ (u a b)) (preTangentSmul (-1 : K) (u a b)) := by
    refine ⟨fun _ => (0,0,0),fun j => ?_,fun e => Fin.elim0 e,fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩
    simp only [preTangentPush,preTangentSmul,φ,smoothAut,negMob_deriv,u,h,sub_self]
    cases C.markPos j <;> simp [pgl2Eval]
  refine ⟨p,φ,u 2 3,u 4 5,rfl,hg 2 3 (by decide),hg 4 5 (by decide),fun c1 c2 h => ?_⟩
  obtain ⟨X,hx,_,_,_⟩ := h
  let t := X 0
  have hh (j : Fin 6) : c1 * (if j = 2 ∨ j = 3 then 1 else 0) +
      c2 * (if j = 4 ∨ j = 5 then 1 else 0) - 0 =
      pgl2Eval t.1 t.2.1 t.2.2 (sixPts 2 j) := hx j
  have h0 : t.2.2 = 0 := by simpa [sixPts,pgl2Eval,Fin.ext_iff] using (hh 0).symm
  have h1 : t.1 = 0 := by simpa [sixPts,pgl2Eval,Fin.ext_iff] using (hh 1).symm
  have h2 : c1 = t.2.1 := by simpa [sixPts,pgl2Eval,Fin.ext_iff,h0,h1] using hh 2
  have h3 : c1 = -t.2.1 := by simpa [sixPts,pgl2Eval,Fin.ext_iff,h0,h1] using hh 3
  have h4 : c2 = t.2.1 * 2 := by simpa [sixPts,pgl2Eval,Fin.ext_iff,h0,h1] using hh 4
  have ht : t.2.1 = 0 := (mul_eq_zero.mp (show (2 : K) * t.2.1 = 0 by linear_combination h3-h2)).resolve_left h₂
  exact ⟨by simpa [ht] using h2,by simpa [ht] using h4⟩

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K]

private def normPts (z : K) : Fin 4 → ProjLine K := ![some 0,some 1,none,some z]

private def normWeight (z : K) (v : Fin 4 → K) :=
  v 3 - (1-z)*v 0 - z*v 1 + (z*z-z)*v 2

private def velPerm (p : Fin 4 → ProjLine K) (g : Mobius K) (σ : Equiv.Perm (Fin 4))
    (v : Fin 4 → K) (i : Fin 4) := mobiusDeriv g (p (σ.symm i)) * v (σ.symm i)

private theorem normKlein_explicit (z : K) (h0 : z ≠ 0) (h1 : z ≠ 1)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4) :
    ∃ g : Mobius K, (∀ i, mobiusAct g (normPts z i) = normPts z (σ i)) ∧
      ∀ v : Fin 4 → K, normWeight z (velPerm (normPts z) g σ v) = normWeight z v := by
  have hz1 : z + -1 ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr h1
  have h1z : 1 + -z ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr h1.symm
  have hza : -z ≠ 0 := neg_ne_zero.2 h0
  let a : Mobius K := ⟨z,-z,1,-z,by
    have h : z * -z - -z * 1 = z * (1 + -z) := by ring
    rw [h]; exact mul_ne_zero h0 h1z⟩
  let b : Mobius K := ⟨0,z,1,0,by simpa using hza⟩
  have hcz : -1 + z ≠ 0 := by simpa [add_comm] using hz1
  let c : Mobius K := ⟨1,-z,1,-1,by simpa using hcz⟩
  have ha : z * -z - -z ≠ 0 := by
    rw [show z * -z - -z = z * (1 + -z) by ring]
    exact mul_ne_zero h0 h1z
  have hb : (0 : K) - z ≠ 0 := by simpa
  have hc : -1 - -z ≠ 0 := by
    rw [show (-1 : K) - -z = z + -1 by ring]
    exact hz1
  simp only [kleinV4,List.mem_cons,List.mem_nil_iff,or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · refine ⟨mobiusId,fun i => ?_,fun v => ?_⟩
    · cases he : normPts z i <;> simp [he,mobiusAct,mobiusId]
    · simp [normWeight,velPerm,derivative_id]
  · refine ⟨a,fun i => ?_,fun v => ?_⟩
    · fin_cases i <;>
        simp [a,normPts,mobiusAct,Equiv.swap_apply_def,hza,h1z] <;> field_simp
    · simp [a,normWeight,velPerm,normPts,mobiusDeriv,Equiv.swap_apply_def,hza,h1z]
      simp only [sub_eq_add_neg]
      field_simp [ha,h0,h1,h1z,hza,sub_ne_zero.mpr h1,sub_ne_zero.mpr h1.symm] <;> ring_nf
      field_simp [sub_ne_zero.mpr h1.symm,sub_ne_zero.mpr h1,h1z,hz1] <;> ring
  · refine ⟨b,fun i => ?_,fun v => ?_⟩
    · fin_cases i <;>
        simp [b,normPts,mobiusAct,Equiv.swap_apply_def,h0]
    · simp [b,normWeight,velPerm,normPts,mobiusDeriv,Equiv.swap_apply_def,h0]
      field_simp [ha,h0,h1,h1z,hza,sub_ne_zero.mpr h1,sub_ne_zero.mpr h1.symm] <;> ring
  · refine ⟨c,fun i => ?_,fun v => ?_⟩
    · fin_cases i <;>
        simp [c,normPts,mobiusAct,Equiv.swap_apply_def,hz1] <;> field_simp
    · simp [c,normWeight,velPerm,normPts,mobiusDeriv,Equiv.swap_apply_def,hz1]
      simp only [sub_eq_add_neg]
      field_simp [hc,hz1,hcz,ha,h0,h1,h1z,hza] <;> ring

private theorem normGauge (z : K) (h0 : z ≠ 0) (h1 : z ≠ 1)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4)
    (g : Mobius K) (hg : ∀ i, mobiusAct g (normPts z i) = normPts z (σ i))
    (v : Fin 4 → K) :
    ∃ t : K × K × K, ∀ i,
      velPerm (normPts z) g σ v i - v i = pgl2Eval t.1 t.2.1 t.2.2 (normPts z i) := by
  obtain ⟨f,hf,hw⟩ := normKlein_explicit z h0 h1 σ hσ
  have he : MobiusEquiv g f := equiv_of_actions _ _
    (same_three _ _ (p0 := normPts z 0) (p1 := normPts z 1) (p2 := normPts z 2)
      (by simp [normPts]) (by simp [normPts]) (by simp [normPts])
      ((hg 0).trans (hf 0).symm) ((hg 1).trans (hf 1).symm) ((hg 2).trans (hf 2).symm))
  have hvel : velPerm (normPts z) g σ v = velPerm (normPts z) f σ v := by
    funext i
    simp only [velPerm,derivative_equiv g f he]
  let w i := velPerm (normPts z) g σ v i - v i
  have hw0 : normWeight z w = 0 := by
    dsimp [normWeight,w]
    rw [hvel]
    have h := hw v
    dsimp [normWeight] at h
    linear_combination h
  refine ⟨(w 0,w 1-w 0+w 2,-w 2),fun i => ?_⟩
  change w i = _
  fin_cases i <;> simp [normPts,pgl2Eval] <;> first | ring | skip
  change _ = _ at hw0
  unfold normWeight at hw0
  linear_combination hw0

private theorem derivative_inv (g : Mobius K) (p : ProjLine K) :
    mobiusDeriv (invMob g) (mobiusAct g p) * mobiusDeriv g p = 1 := by
  rw [← derivative_mul]
  have he := equiv_of_actions (mobiusMul (invMob g) g) (mobiusId : Mobius K) (fun x => by
    rw [act_mul,act_inv]
    cases x <;> simp [mobiusId,mobiusAct])
  rw [derivative_equiv _ _ he,derivative_id]

private theorem klein_complete (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4) :
    InSmoothIsotropy p σ ∧
    crossRatio ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩ = crossRatio p ∧
    ∃ φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 4) p),
      φ.perm = σ ∧ ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
  have hcr := klein_cross p σ hσ
  obtain ⟨g,hg⟩ := map_four p (reindex4 p σ) hcr.symm
  change ∀ i, mobiusAct g (p.pts i) = p.pts (σ i) at hg
  let φ := smoothAut (p := p) (by decide : 3 ≤ 4) σ g hg
  refine ⟨⟨g,hg⟩,hcr,φ,rfl,fun u => ?_⟩
  let p0 := p.pts 0
  let p1 := p.pts 1
  let p2 := p.pts 2
  have ne (i j : Fin 4) (h : i ≠ j) := p.inj.ne h
  let a := normalize p0 p1 p2 (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
  obtain ⟨ha0,ha1,ha2⟩ := act_normalize p0 p1 p2 (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
  change mobiusAct a p0 = _ at ha0
  change mobiusAct a p1 = _ at ha1
  change mobiusAct a p2 = _ at ha2
  have hnon : mobiusAct a (p.pts 3) ≠ none :=
    fun h => ne 3 2 (by decide) (act_injective a (h.trans ha2.symm))
  obtain ⟨z,hz⟩ : ∃ z, mobiusAct a (p.pts 3) = some z := by
    cases he : mobiusAct a (p.pts 3)
    · exact (hnon he).elim
    · exact ⟨_,rfl⟩
  have h0 : z ≠ 0 := fun h => ne 3 0 (by decide) (act_injective a (by rw [hz,h]; exact ha0.symm))
  have h1 : z ≠ 1 := fun h => ne 3 1 (by decide) (act_injective a (by rw [hz,h]; exact ha1.symm))
  have H (i : Fin 4) : mobiusAct a (p.pts i) = normPts z i := by
    fin_cases i <;> assumption
  let f := mobiusMul a (mobiusMul g (invMob a))
  have hf (i : Fin 4) : mobiusAct f (normPts z i) = normPts z (σ i) := by
    change mobiusAct (mobiusMul a (mobiusMul g (invMob a))) _ = _
    rw [← H i,act_mul,act_mul,act_inv,hg,H]
  let v (i : Fin 4) := mobiusDeriv a (p.pts i) * u.dMark i
  obtain ⟨t,ht⟩ := normGauge z h0 h1 σ hσ f hf v
  refine ⟨fun _ => flowTransport (invMob a) t,fun i => ?_,
    fun e => Fin.elim0 e,fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩
  let j := σ.symm i
  have hji : σ j = i := σ.apply_symm_apply i
  have hj : mobiusAct g (p.pts j) = p.pts i := (hg j).trans (congrArg p.pts hji)
  have hff : mobiusDeriv f (normPts z j) =
      mobiusDeriv a (p.pts i) * (mobiusDeriv g (p.pts j) * mobiusDeriv (invMob a) (normPts z j)) := by
    simp only [f,derivative_mul,act_mul,← H j,act_inv,hj]
  have hh := ht i
  change mobiusDeriv f (normPts z j) * v j - v i = _ at hh
  rw [hff] at hh
  dsimp [v] at hh
  have hi_j := derivative_inv a (p.pts j)
  rw [H j] at hi_j
  have hi_i := derivative_inv a (p.pts i)
  have he := eval_transport (invMob a) t (normPts z i)
  rw [← hh,← H i,act_inv] at he
  rw [H i] at he
  change mobiusDeriv g (p.pts j) * u.dMark j - u.dMark i =
    pgl2Eval (flowTransport (invMob a) t).1 (flowTransport (invMob a) t).2.1
      (flowTransport (invMob a) t).2.2 (p.pts i)
  rw [← he]
  calc
    _ = (mobiusDeriv (invMob a) (mobiusAct a (p.pts i)) * mobiusDeriv a (p.pts i)) *
        (mobiusDeriv (invMob a) (normPts z j) * mobiusDeriv a (p.pts j)) *
        (mobiusDeriv g (p.pts j) * u.dMark j) -
        (mobiusDeriv (invMob a) (mobiusAct a (p.pts i)) * mobiusDeriv a (p.pts i)) * u.dMark i := by
          rw [hi_i,hi_j]
          simp
    _ = _ := by rw [H i]; ring

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

private theorem charZero_of_has (hK : HasCharZero K) : CharZero K := by
  have hc (a b : ℕ) (hle : a ≤ b) (h : (a : K) = (b : K)) : a = b := by
    by_contra hn
    apply hK (b-a) (by omega)
    rw [Nat.cast_sub hle,h,sub_self]
  exact ⟨fun a b h => (le_total a b).elim (fun hle => hc a b hle h)
    (fun hle => (hc b a hle h.symm).symm)⟩

private def tailVert (i j a : Fin n) : Fin 2 := if a = i ∨ a = j then 1 else 0

private def tailPos (K : Type*) [Field K] (i j a : Fin n) : ProjLine K :=
  some (if a = i then 0 else if a = j then 1 else (a.val : K))

private theorem tailVert_card (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) (v : Fin 2) :
    2 ≤ Fintype.card {a : Fin n // tailVert i j a = v} := by
  fin_cases v
  · have hsum := Fintype.card_congr (Equiv.sumCompl (fun a : Fin n => tailVert i j a = 0))
    rw [Fintype.card_sum,Fintype.card_fin] at hsum
    have hle : Fintype.card {a : Fin n // ¬ tailVert i j a = 0} ≤ 2 := by
      apply Fintype.card_le_of_injective (fun a : {a : Fin n // ¬ tailVert i j a = 0} =>
        if a.val = i then (0 : Fin 2) else 1)
      intro a b h
      have hh (x : {a : Fin n // ¬ tailVert i j a = 0}) : x.val = i ∨ x.val = j := by
        by_contra h
        exact x.property (if_neg h)
      apply Subtype.ext
      rcases hh a with ha | ha <;> rcases hh b with hb | hb <;> simp [ha,hb,hij.symm] at h ⊢
    change 2 ≤ Fintype.card {a : Fin n // tailVert i j a = 0}
    omega
  · have hi : tailVert i j i = 1 := if_pos (Or.inl rfl)
    have hj : tailVert i j j = 1 := if_pos (Or.inr rfl)
    let f : Fin 2 → {a : Fin n // tailVert i j a = 1} := ![⟨i,hi⟩,⟨j,hj⟩]
    have hf : Injective f := by
      intro a b hab
      have hx := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> simp [f,hij,hij.symm] at hx ⊢
    simpa using Fintype.card_le_of_injective f hf

private def tailCurve [CharZero K] (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) : StableCurve K n where
  numEdges := 1
  end0 := fun _ => 0
  end1 := fun _ => 1
  no_loop := fun _ => by decide
  connected := fun u v => by
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact .step (.refl _) ⟨0, Or.inl ⟨rfl,rfl⟩⟩
    · exact .step (.refl _) ⟨0, Or.inr ⟨rfl,rfl⟩⟩
    · exact .refl _
  markVert := tailVert i j
  markPos := tailPos K i j
  nodePos0 := fun _ => none
  nodePos1 := fun _ => none
  mark_disj := fun a b hv hp => by
    unfold tailVert at hv
    unfold tailPos at hp
    by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j <;> simp [ha,hb] at hv
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij,hij.symm] at hp ⊢
    · push_neg at ha hb
      simpa [ha,hb,Fin.ext_iff] using hp
  node0_disj := fun _ _ _ _ => Subsingleton.elim _ _
  node1_disj := fun _ _ _ _ => Subsingleton.elim _ _
  node01_disj := fun _ _ h => (show (0 : Fin 2) ≠ 1 by decide) h |>.elim
  mark_node0_disj := fun _ _ _ => Option.some_ne_none _
  mark_node1_disj := fun _ _ _ => Option.some_ne_none _
  stable := fun v => by
    have hv : v = 0 ∨ v = 1 := by fin_cases v <;> decide
    have hc := tailVert_card hn i j hij v
    rw [← card_filter_range] at hc
    have he : (List.finRange 1).countP (fun _ => decide ((0 : Fin 2) = v)) +
        (List.finRange 1).countP (fun _ => decide ((1 : Fin 2) = v)) = 1 := by
      rcases hv with rfl | rfl <;> decide
    omega

private theorem finOneTail : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl

private theorem finTwoCases_one {α : Sort*} (a : α) (b : Fin 1 → α) :
    Fin.cases a b (1 : Fin 2) = b 0 := rfl

private def affineFlip (s : K) : Mobius K := ⟨-1,s,0,1,by simp⟩

private theorem flip_deriv (s : K) (p : ProjLine K) : mobiusDeriv (affineFlip s) p = -1 := by
  cases p <;> simp [mobiusDeriv,affineFlip]

private def tailAut [CharZero K] (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    StableCurveAut (tailCurve (K := K) hn i j hij) where
  perm := Equiv.swap i j
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := Fin.cases mobiusId (fun _ => affineFlip 1)
  mark_vert_compat := fun a => by
    change tailVert i j ((Equiv.swap i j) a) = tailVert i j a
    by_cases ha : a = i ∨ a = j
    · rcases ha with rfl | rfl <;> simp [tailVert]
    · obtain ⟨hi,hj⟩ := not_or.mp ha
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  mark_pos_compat := fun a => by
    change mobiusAct (Fin.cases mobiusId (fun _ => affineFlip 1) (tailVert i j a))
      (tailPos K i j a) = tailPos K i j ((Equiv.swap i j) a)
    by_cases ha : a = i ∨ a = j
    · rcases ha with rfl | rfl <;>
        simp [tailVert,tailPos,hij,hij.symm,finTwoCases_one,mobiusAct,affineFlip]
    · obtain ⟨hi,hj⟩ := not_or.mp ha
      simp [Equiv.swap_apply_of_ne_of_ne hi hj,tailVert,tailPos,hi,hj,mobiusAct,mobiusId]
  edge_compat := fun e => by
    refine ⟨rfl,rfl,?_,?_⟩
    · change mobiusAct (mobiusId : Mobius K) none = none
      simp [mobiusAct,mobiusId]
    · change mobiusAct (affineFlip (1 : K)) none = none
      simp [mobiusAct,affineFlip]

private theorem boundary_swap (hK : HasCharZero K) (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ C : StableCurve K n, C.numEdges = 1 ∧ InCurveIsotropy C (Equiv.swap i j) := by
  letI := charZero_of_has hK
  exact ⟨tailCurve hn i j hij,rfl,tailAut hn i j hij,rfl⟩

private theorem boundary_tangent (hK : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
    ∃ (C : StableCurve K n) (φ : StableCurveAut C) (uNeg : PreTangent K C),
      C.numEdges = 1 ∧ φ.perm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      ¬ GaugeEquiv C uNeg ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ∧
      GaugeEquiv C (preTangentPush φ uNeg) (preTangentSmul (-1 : K) uNeg) ∧
      ∀ w : PreTangent K C, ∃ α : K, ∃ wPos : PreTangent K C,
        GaugeEquiv C (preTangentPush φ wPos) wPos ∧
        GaugeEquiv C w (preTangentAdd (preTangentSmul α uNeg) wPos) := by
  letI := charZero_of_has hK
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j,Fin.ext_iff]
  let C : StableCurve K n := tailCurve (by omega) i j hij
  let φ : StableCurveAut C := tailAut (by omega) i j hij
  let u : PreTangent K C := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1⟩
  have sm (w : PreTangent K C) (e : Fin C.numEdges) : (preTangentPush φ w).smooth e = -w.smooth e := by
    change mobiusDeriv (mobiusId : Mobius K) none * mobiusDeriv (affineFlip (1 : K)) none * w.smooth e = _
    simp [derivative_id,flip_deriv]
  let e0 : Fin C.numEdges := ⟨0,by change 0 < 1; omega⟩
  have nm0 (w : PreTangent K C) (e : Fin C.numEdges) : (preTangentPush φ w).dNode0 e = w.dNode0 e := by
    change mobiusDeriv (mobiusId : Mobius K) none * w.dNode0 e = _
    simp [derivative_id]
  have nm1 (w : PreTangent K C) (e : Fin C.numEdges) : (preTangentPush φ w).dNode1 e = -w.dNode1 e := by
    change mobiusDeriv (affineFlip (1 : K)) none * w.dNode1 e = _
    simp [flip_deriv]
  have dm (w : PreTangent K C) (a : Fin n) :
      (preTangentPush φ w).dMark a =
        if a = i ∨ a = j then -w.dMark ((Equiv.swap i j) a) else w.dMark a := by
    simp only [preTangentPush,φ,tailAut,Equiv.symm_swap]
    change mobiusDeriv (Fin.cases mobiusId (fun _ => affineFlip (1 : K)) (tailVert i j ((Equiv.swap i j) a))) (tailPos K i j ((Equiv.swap i j) a)) * w.dMark ((Equiv.swap i j) a) = _
    by_cases ha : a = i ∨ a = j
    · rcases ha with rfl | rfl <;> simp [C,tailCurve,tailVert,finTwoCases_one,derivative_id,flip_deriv,hij,hij.symm]
    · obtain ⟨hi,hj⟩ := not_or.mp ha
      simp [C,tailCurve,tailVert,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj,derivative_id]
  refine ⟨C,φ,u,rfl,rfl,?_,?_,?_⟩
  · rintro ⟨_,_,_,_,hs⟩
    exact one_ne_zero (hs e0)
  · refine ⟨fun _ => (0,0,0),fun a => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
    · rw [dm]
      change (if a = i ∨ a = j then -0 else 0) - (-1 : K) * 0 =
        pgl2Eval 0 0 0 (C.markPos a)
      cases hh : C.markPos a <;> simp [pgl2Eval,hh]
    · rw [nm0]
      change (0 : K) - (-1 : K) * 0 = pgl2Eval 0 0 0 none
      simp [pgl2Eval]
    · rw [nm1]
      change -(0 : K) - (-1 : K) * 0 = pgl2Eval 0 0 0 none
      simp [pgl2Eval]
    · rw [sm]
      change -(1 : K) = (-1 : K) * 1
      simp
  · intro w
    let wPos : PreTangent K C := ⟨w.dMark,w.dNode0,w.dNode1,fun _ => 0⟩
    let α := w.smooth e0
    refine ⟨α,wPos,?_,?_⟩
    · let a := -w.dMark j - w.dMark i
      let c := (2 : K) * w.dNode1 e0
      let X : Fin 2 → K × K × K := Fin.cases (0,0,0) (fun _ => (a,-c,c))
      refine ⟨X,fun b => ?_,
        fun e => ?_,fun e => ?_,fun e => ?_⟩
      · rw [dm]
        change (if b = i ∨ b = j then -w.dMark ((Equiv.swap i j) b) else w.dMark b) -
          w.dMark b = pgl2Eval (X (tailVert i j b)).1 (X (tailVert i j b)).2.1 (X (tailVert i j b)).2.2 (tailPos K i j b)
        by_cases hb : b = i ∨ b = j
        · rcases hb with rfl | rfl <;>
            simp [C,tailCurve,tailVert,tailPos,pgl2Eval,X,wPos,a,c,hij,hij.symm,finTwoCases_one] <;> ring
        · obtain ⟨hi,hj⟩ := not_or.mp hb
          simp [C,tailCurve,tailVert,tailPos,pgl2Eval,X,hi,hj]
      · rw [nm0]
        change w.dNode0 e - w.dNode0 e = pgl2Eval (0 : K) 0 0 none
        simp [pgl2Eval]
      · have he : e = e0 := by apply Fin.ext; have hh := e.isLt; change e.val < 1 at hh; change e.val = 0; omega
        rw [he,nm1]
        change -w.dNode1 e0 - w.dNode1 e0 = -c
        dsimp [c]
        ring
      · rw [sm]
        change -(0 : K) = 0
        simp
    · refine ⟨fun _ => (0,0,0),fun a => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
      · cases h : C.markPos a <;> simp [wPos,u,preTangentAdd,preTangentSmul,pgl2Eval,h]
      · simp [wPos,u,preTangentAdd,preTangentSmul,C,tailCurve,pgl2Eval]
      · simp [wPos,u,preTangentAdd,preTangentSmul,C,tailCurve,pgl2Eval]
      · have he : e = e0 := by apply Fin.ext; have hh := e.isLt; change e.val < 1 at hh; change e.val = 0; omega
        simp [he,wPos,u,preTangentAdd,preTangentSmul,α]

end OMA.Proof485321


namespace OMA.Proof485321

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

private theorem family_of_bits {k n : ℕ} (C : StableCurve K n)
    (φ : (Fin k → Bool) → StableCurveAut C) (hφ : Injective (fun b => (φ b).perm)) :
    ∃ G : List (Equiv.Perm (Fin n)), G.Nodup ∧ G.length = 2^k ∧ ∀ σ ∈ G, InCurveIsotropy C σ := by
  classical
  let f := (Fintype.equivFin (Fin k → Bool)).symm
  let g j := (φ (f j)).perm
  refine ⟨List.ofFn g,List.nodup_ofFn.2 (hφ.comp f.injective),by simp [Fintype.card_fun],?_⟩
  intro σ h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.1 h
  exact ⟨φ (f j),rfl⟩

private def pairLabel {k : ℕ} : Fin (2*k) ≃ Fin 2 × Fin k := finProdFinEquiv.symm

private def starCurve (k : ℕ) (hk : 3 ≤ k) : StableCurve K (2*k) where
  numEdges := k
  end0 := fun _ => 0
  end1 := Fin.succ
  no_loop := fun e => (Fin.succ_ne_zero e).symm
  connected := fun u v => by
    have hr (w : Fin (k+1)) (p : Fin (k+1)) (h : DualReach (fun _ : Fin k => 0) Fin.succ p 0) :
        DualReach (fun _ : Fin k => 0) Fin.succ p w := by
      refine Fin.cases h (fun e => .step h ⟨e,Or.inl ⟨rfl,rfl⟩⟩) w
    apply hr
    exact Fin.cases (.refl 0) (fun e => .step (.refl e.succ) ⟨e,Or.inr ⟨rfl,rfl⟩⟩) u
  markVert := fun i => (pairLabel i).2.succ
  markPos := fun i => some ((pairLabel i).1.val : K)
  nodePos0 := fun e => some (e.val : K)
  nodePos1 := fun _ => none
  mark_disj := fun i j hv hp => by
    apply pairLabel.injective
    exact Prod.ext (Fin.ext (Nat.cast_inj.mp (Option.some.inj hp))) ((Fin.succ_injective _ ) hv)
  node0_disj := fun e f _ h => Fin.ext (Nat.cast_inj.mp (Option.some.inj h))
  node1_disj := fun e f h _ => (Fin.succ_injective _) h
  node01_disj := fun _ _ _ => Option.some_ne_none _
  mark_node0_disj := fun i _ h => ((pairLabel i).2.succ_ne_zero h).elim
  mark_node1_disj := fun _ _ _ => Option.some_ne_none _
  stable := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · simpa [hk]
    · have ht : 2 ≤ Fintype.card {i : Fin (2*k) // (pairLabel i).2.succ = e.succ} := by
        let f (j : Fin 2) : {i : Fin (2*k) // (pairLabel i).2.succ = e.succ} :=
          ⟨pairLabel.symm (j,e),by rw [Equiv.apply_symm_apply]⟩
        have hf : Injective f := fun i j h =>
          congrArg Prod.fst (pairLabel.symm.injective (congrArg Subtype.val h))
        simpa using Fintype.card_le_of_injective f hf
      rw [← card_filter_range] at ht
      have hs : 0 < (List.finRange k).countP (fun f => decide (f.succ = e.succ)) := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact List.countP_eq_zero.mp hz e (by simp) (by simp)
      omega

private def bitPerm (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else Equiv.refl _

private def pairFlip {k : ℕ} (b : Fin k → Bool) : Equiv.Perm (Fin 2 × Fin k) where
  toFun := fun x => (bitPerm (b x.2) x.1,x.2)
  invFun := fun x => ((bitPerm (b x.2)).symm x.1,x.2)
  left_inv := fun x => Prod.ext ((bitPerm (b x.2)).symm_apply_apply x.1) rfl
  right_inv := fun x => Prod.ext ((bitPerm (b x.2)).apply_symm_apply x.1) rfl

private def starAut {k : ℕ} (hk : 3 ≤ k) (b : Fin k → Bool) :
    StableCurveAut (starCurve (K := K) k hk) where
  perm := pairLabel.trans ((pairFlip b).trans pairLabel.symm)
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := Fin.cases mobiusId (fun j => if b j then affineFlip 1 else mobiusId)
  mark_vert_compat := fun i => by
    change (pairLabel (pairLabel.symm ((pairFlip b) (pairLabel i)))).2.succ = _
    rw [Equiv.apply_symm_apply]
    rfl
  mark_pos_compat := fun i => by
    change mobiusAct (if b (pairLabel i).2 then affineFlip 1 else mobiusId)
      (some ((pairLabel i).1.val : K)) =
      some ((pairLabel (pairLabel.symm ((pairFlip b) (pairLabel i)))).1.val : K)
    rw [Equiv.apply_symm_apply]
    generalize he : pairLabel i = x
    rcases x with ⟨j,e⟩
    cases hb : b e <;> fin_cases j <;> simp [hb,bitPerm,pairFlip,mobiusAct,mobiusId,affineFlip]
  edge_compat := fun e => by
    refine ⟨rfl,rfl,?_,?_⟩
    · change mobiusAct (mobiusId : Mobius K) (some (e.val : K)) = some (e.val : K)
      simp [mobiusAct,mobiusId]
    · change mobiusAct (if b e then affineFlip 1 else mobiusId) none = none
      cases b e <;> simp [mobiusAct,mobiusId,affineFlip]

private theorem starAut_inj {k : ℕ} (hk : 3 ≤ k) :
    Injective (fun b => (starAut (K := K) hk b).perm) := by
  intro b c h
  funext e
  have he := congrArg (fun σ : Equiv.Perm (Fin (2*k)) =>
    (pairLabel (σ (pairLabel.symm (0,e)))).1) h
  change (pairLabel (pairLabel.symm ((pairFlip b) (pairLabel (pairLabel.symm (0,e)))))).1 =
    (pairLabel (pairLabel.symm ((pairFlip c) (pairLabel (pairLabel.symm (0,e)))))).1 at he
  simp only [Equiv.apply_symm_apply] at he
  change bitPerm (b e) 0 = bitPerm (c e) 0 at he
  cases hb : b e <;> cases hc : c e <;> simp [hb,hc,bitPerm] at he ⊢

private def twoTailAut (b : Fin 2 → Bool) :
    StableCurveAut (tailCurve (K := K) (n := 4) (by decide) 0 1 (by decide)) where
  perm := ((if b 0 then Equiv.swap 0 1 else Equiv.refl _).trans
    (if b 1 then Equiv.swap 2 3 else Equiv.refl _))
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := Fin.cases (if b 1 then affineFlip 5 else mobiusId)
    (fun _ => if b 0 then affineFlip 1 else mobiusId)
  mark_vert_compat := fun i => by
    cases h0 : b 0 <;> cases h1 : b 1 <;> fin_cases i <;> rfl
  mark_pos_compat := fun i => by
    change mobiusAct (Fin.cases (if b 1 then affineFlip (5 : K) else mobiusId)
      (fun _ => if b 0 then affineFlip (1 : K) else mobiusId) (tailVert 0 1 i))
      (tailPos K 0 1 i) =
      tailPos K 0 1 (((if b 0 then Equiv.swap 0 1 else Equiv.refl _).trans
        (if b 1 then Equiv.swap 2 3 else Equiv.refl _)) i)
    cases h0 : b 0 <;> cases h1 : b 1 <;> fin_cases i <;>
      norm_num [h0,h1,tailVert,tailPos,finTwoCases_one,mobiusAct,mobiusId,affineFlip,Equiv.swap_apply_def,Fin.ext_iff]
  edge_compat := fun e => by
    refine ⟨rfl,rfl,?_,?_⟩
    · change mobiusAct (if b 1 then affineFlip (5 : K) else mobiusId) none = none
      cases b 1 <;> simp [affineFlip,mobiusId,mobiusAct]
    · change mobiusAct (if b 0 then affineFlip (1 : K) else mobiusId) none = none
      cases b 0 <;> simp [affineFlip,mobiusId,mobiusAct]

private theorem twoTailAut_inj : Injective (fun b => (twoTailAut (K := K) b).perm) := by
  intro b c h
  funext i
  fin_cases i
  · have he := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) h
    cases hb : b 0 <;> cases hc : c 0  <;> cases h1 : b 1 <;> cases h2 : c 1
    all_goals norm_num [twoTailAut,hb,hc,h1,h2,Equiv.swap_apply_def,Fin.ext_iff] at he
    all_goals simp [hb,hc]
  · have he := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 2) h
    cases hb : b 1 <;> cases hc : c 1  <;> cases h1 : b 0 <;> cases h2 : c 0
    all_goals norm_num [twoTailAut,hb,hc,h1,h2,Equiv.swap_apply_def,Fin.ext_iff] at he
    all_goals simp [hb,hc]

omit [CharZero K] in
private theorem boundary_many (hK : HasCharZero K) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (C : StableCurve K (2 * k)) (G : List (Equiv.Perm (Fin (2 * k)))),
      G.Nodup ∧ G.length = 2 ^ k ∧ ∀ σ ∈ G, InCurveIsotropy C σ := by
  letI := charZero_of_has hK
  by_cases h : 3 ≤ k
  · exact ⟨starCurve k h, family_of_bits _ (starAut h) (starAut_inj h)⟩
  · have he : k = 2 := by omega
    subst k
    exact ⟨tailCurve (by decide) 0 1 (by decide),family_of_bits _ twoTailAut twoTailAut_inj⟩

end OMA.Proof485321

open OMA.Proof485321

theorem OMA.solution : type_of% @OMA.S_mo_485321.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro K _ _
    exact ⟨triple,fun _ => stable_faithful,fun _ => three_fixed,fun _ => no_swap⟩
  · intro K _ _
    exact ⟨klein_complete,generic_asymmetric⟩
  · intro K _ _
    exact ⟨fun _ => count_family,octahedral⟩
  · intro K _ _
    exact ⟨fun _ => valence,fun _ => fixedVertexOrEdge,boundary_swap,boundary_many⟩
  · intro K _ _
    exact ⟨fun _ => tangent_functor,boundary_tangent,smooth_anti_two⟩
