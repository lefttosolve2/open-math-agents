import OMAStatements.S_mo_408562

open OMA.S_mo_408562
open Set

namespace OMA.P_mo_408562

theorem roots {a b x : ℝ} (h : x*x = (a+b)*x-a*b) : x = a ∨ x = b := by
  have h' : (x-a)*(x-b) = 0 := by nlinarith
  simpa [sub_eq_zero] using mul_eq_zero.mp h'

theorem crossing (a b c d : ℝ) (p : Plane)
    (hp : a < p.1 ∧ p.1 < b ∧ p.2 = (a+b)*p.1-a*b)
    (hq : c < p.1 ∧ p.1 < d ∧ p.2 = (c+d)*p.1-c*d)
    (hne : a+b ≠ c+d) :
    ProperCrossing {q | a < q.1 ∧ q.1 < b ∧ q.2 = (a+b)*q.1-a*b}
      {q | c < q.1 ∧ q.1 < d ∧ q.2 = (c+d)*q.1-c*d} p := by
  let H : Plane ≃ₜ Plane :=
    { toFun := fun q => (q.2-(c+d)*q.1+c*d, q.2-(a+b)*q.1+a*b)
      invFun := fun q =>
        let x := (q.1-q.2-c*d+a*b)/(a+b-(c+d))
        (x, q.2+(a+b)*x-a*b)
      left_inv := by
        intro q
        have h : a+b-(c+d) ≠ 0 := sub_ne_zero.mpr hne
        have hx : (q.2-(c+d)*q.1+c*d-(q.2-(a+b)*q.1+a*b)-c*d+a*b)/(a+b-(c+d)) = q.1 := by
          apply (div_eq_iff h).mpr
          ring
        exact Prod.ext hx (by dsimp; rw [hx]; ring)
      right_inv := by
        intro q
        apply Prod.ext
        · dsimp
          field_simp [sub_ne_zero.mpr hne]
          <;> ring
        · dsimp
          ring
      continuous_toFun := by fun_prop
      continuous_invFun := by dsimp; fun_prop }
  let U : Set Plane := {q | a < q.1 ∧ q.1 < b ∧ c < q.1 ∧ q.1 < d}
  have hu : IsOpen U := by
    rw [show U = (fun q : Plane => q.1) ⁻¹' (Ioo a b ∩ Ioo c d) from by
      ext q; simp [U, and_assoc]]
    exact (isOpen_Ioo.inter isOpen_Ioo).preimage continuous_fst
  let h := H.toOpenPartialHomeomorphOfImageEq U hu (H '' U) rfl
  refine ⟨h, ⟨hp.1, hp.2.1, hq.1, hq.2.1⟩, ?_, ?_, ?_⟩
  · change (p.2-(c+d)*p.1+c*d, p.2-(a+b)*p.1+a*b) = (0,0)
    apply Prod.ext <;> dsimp <;> linarith [hp.2.2, hq.2.2]
  · change H '' ({q | a < q.1 ∧ q.1 < b ∧ q.2 = (a+b)*q.1-a*b} ∩ U) =
      {q | q ∈ H '' U ∧ q.2 = 0}
    ext q
    constructor
    · rintro ⟨r, ⟨hr, hu⟩, rfl⟩
      exact ⟨⟨r, hu, rfl⟩, by change r.2-(a+b)*r.1+a*b = 0; linarith [hr.2.2]⟩
    · rintro ⟨⟨r, hu, rfl⟩, hr⟩
      change r.2-(a+b)*r.1+a*b = 0 at hr
      exact ⟨r, ⟨⟨hu.1, hu.2.1, by linarith⟩, hu⟩, rfl⟩
  · change H '' ({q | c < q.1 ∧ q.1 < d ∧ q.2 = (c+d)*q.1-c*d} ∩ U) =
      {q | q ∈ H '' U ∧ q.1 = 0}
    ext q
    constructor
    · rintro ⟨r, ⟨hr, hu⟩, rfl⟩
      exact ⟨⟨r, hu, rfl⟩, by change r.2-(c+d)*r.1+c*d = 0; linarith [hr.2.2]⟩
    · rintro ⟨⟨r, hu, rfl⟩, hr⟩
      change r.2-(c+d)*r.1+c*d = 0 at hr
      exact ⟨r, ⟨⟨hu.2.2.1, hu.2.2.2, by linarith⟩, hu⟩, rfl⟩

end OMA.P_mo_408562

open OMA.P_mo_408562

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_408562.main := by
  classical
  intro V _ G S _ _
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (deleteVertices G S).ConnectedComponent
  let i := Fintype.equivFin V
  let j := Fintype.equivFin (deleteVertices G S).ConnectedComponent
  let g : V → ℕ := fun v => if h : v ∉ S then (j ((deleteVertices G S).connectedComponentMk ⟨v,h⟩)).val + 1 else 0
  let N : ℝ := Fintype.card V + 1
  have Npos : 0 < N := by dsimp [N]; positivity
  let x : V → ℝ := fun v => (g v : ℝ) + (i v).val / N
  have hx (v : V) : (g v : ℝ) ≤ x v ∧ x v < (g v : ℝ)+1 := by
    have h : ((i v).val : ℝ) < N := by
      dsimp [N]
      have := (i v).isLt
      exact_mod_cast (show (i v).val < Fintype.card V + 1 by omega)
    have h0 : 0 ≤ ((i v).val : ℝ) := by positivity
    dsimp [x]
    constructor
    · linarith [div_nonneg h0 Npos.le]
    · linarith [(div_lt_one Npos).mpr h]
  have hlt (v w : V) (h : g v < g w) : x v < x w := by
    have hh : (g v : ℝ)+1 ≤ (g w : ℝ) := by exact_mod_cast h
    linarith [(hx v).2, (hx w).1]
  have xi : Function.Injective x := by
    intro v w h
    have hg : g v = g w := by
      rcases lt_trichotomy (g v) (g w) with hh | hh | hh
      · exact (ne_of_lt (hlt v w hh) h).elim
      · exact hh
      · exact (ne_of_lt (hlt w v hh) h.symm).elim
    apply i.injective
    apply Fin.ext
    dsimp [x] at h
    rw [hg] at h
    have hh : ((i v).val : ℝ) / N = ((i w).val : ℝ) / N := by linarith
    have hh' := (div_left_inj' (ne_of_gt Npos)).mp hh
    exact_mod_cast hh'
  let A : G.edgeSet → V := fun e =>
    if x e.val.out.1 < x e.val.out.2 then e.val.out.1 else e.val.out.2
  let B : G.edgeSet → V := fun e =>
    if x e.val.out.1 < x e.val.out.2 then e.val.out.2 else e.val.out.1
  have hm (e : G.edgeSet) : e.val = s(A e, B e) := by
    dsimp [A,B]
    split <;> rename_i h
    · exact e.val.out_eq.symm
    · rw [Sym2.eq_swap]; exact e.val.out_eq.symm
  have hab (e : G.edgeSet) : x (A e) < x (B e) := by
    have hne : e.val.out.1 ≠ e.val.out.2 := by
      intro he
      apply G.not_isDiag_of_mem_edgeSet e.property
      have ho : s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq
      rw [← ho, he]
      simp
    dsimp [A,B]
    split <;> rename_i h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (fun he => hne (xi he)))
  let a := fun e => x (A e)
  let b := fun e => x (B e)
  have ord (e : G.edgeSet) : a e < b e := hab e
  let pos : V → Plane := fun v => (x v, x v*x v)
  let arc : G.edgeSet → unitInterval → Plane := fun e t =>
    let r := a e + (t : ℝ)*(b e-a e)
    (r, (a e+b e)*r-a e*b e)
  have ha (e : G.edgeSet) : arc e 0 = pos (A e) := by
    apply Prod.ext <;> dsimp [arc,pos,a,b] <;> ring
  have hb (e : G.edgeSet) : arc e 1 = pos (B e) := by
    apply Prod.ext <;> dsimp [arc,pos,a,b] <;> ring
  have onLine (e : G.edgeSet) (t : unitInterval) :
      (arc e t).2 = (a e+b e)*(arc e t).1-a e*b e := rfl
  have rootMem (e : G.edgeSet) (v : V)
      (h : x v*x v = (a e+b e)*x v-a e*b e) : v ∈ e.val := by
    rw [hm e, Sym2.mem_iff]
    exact (roots h).imp (fun hh => xi hh) (fun hh => xi hh)
  let D : Drawing G :=
    { position := pos
      position_injective := fun _ _ h => xi (congrArg Prod.fst h)
      arc := arc
      arc_continuous := by intro e; dsimp [arc]; fun_prop
      arc_injective := by
        intro e t u h
        have he := congrArg Prod.fst h
        change a e + (t : ℝ)*(b e-a e) = a e + (u : ℝ)*(b e-a e) at he
        apply Subtype.ext
        exact (mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt (ord e)))) (by linarith)
      endpoints := by
        intro e
        rw [ha e, hb e, hm e]
        change pos '' (↑(s(A e,B e)) : Set V) = _
        rw [Sym2.coe_mk, image_pair]
      avoids_other_vertices := by
        intro e v h
        obtain ⟨t, ht⟩ := h
        apply rootMem e v
        have he := onLine e t
        rw [ht] at he
        exact he }
  have seg (e : G.edgeSet) : edgeInterior D e =
      {q | a e < q.1 ∧ q.1 < b e ∧ q.2 = (a e+b e)*q.1-a e*b e} := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t ∧ t < 1 at ht
      have h0 : 0 < (t : ℝ) := ht.1
      have h1 : (t : ℝ) < 1 := ht.2
      change a e < a e + (t : ℝ)*(b e-a e) ∧ _ ∧ _
      exact ⟨by nlinarith [mul_pos h0 (sub_pos.mpr (ord e))],
        by change a e + (t : ℝ)*(b e-a e) < b e
           nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr (ord e))], onLine e t⟩
    · intro h
      let r := (q.1-a e)/(b e-a e)
      have r0 : 0 < r := div_pos (sub_pos.mpr h.1) (sub_pos.mpr (ord e))
      have r1 : r < 1 := (div_lt_one (sub_pos.mpr (ord e))).mpr (by linarith [h.2.1])
      let t : unitInterval := ⟨r, r0.le, r1.le⟩
      have hr : a e + r*(b e-a e) = q.1 := by
        dsimp [r]; field_simp [ne_of_gt (sub_pos.mpr (ord e))]; ring
      exact ⟨t, ⟨r0,r1⟩, Prod.ext hr (by change (a e+b e)*(a e+r*(b e-a e))-a e*b e = q.2; rw [hr]; exact h.2.2.symm)⟩
  have vertexLine (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
      x v*x v = (a e+b e)*x v-a e*b e := by
    rw [hm e, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> dsimp [a,b] <;> ring
  have slopes (e f : G.edgeSet) (hne : e ≠ f) (p : Plane)
      (he : p.2 = (a e+b e)*p.1-a e*b e)
      (hf : p.2 = (a f+b f)*p.1-a f*b f) : a e+b e ≠ a f+b f := by
    intro hs
    have hp : a e*b e = a f*b f := by rw [hs] at he; linarith
    have hav : A e ∈ f.val := rootMem f _ (by rw [← hs, ← hp]; dsimp [a,b]; ring)
    have hbv : B e ∈ f.val := rootMem f _ (by rw [← hs, ← hp]; dsimp [a,b]; ring)
    apply hne
    apply Subtype.ext
    rw [hm e]
    exact ((Sym2.mem_and_mem_iff (fun he => (ne_of_lt (hab e)) (congrArg x he))).mp ⟨hav,hbv⟩).symm
  have samePoint (e f : G.edgeSet) (p q : Plane) (hs : a e+b e ≠ a f+b f)
      (he : p.2 = (a e+b e)*p.1-a e*b e)
      (hf : p.2 = (a f+b f)*p.1-a f*b f)
      (he' : q.2 = (a e+b e)*q.1-a e*b e)
      (hf' : q.2 = (a f+b f)*q.1-a f*b f) : p = q := by
    have hh : (a e+b e-(a f+b f))*(p.1-q.1) = 0 := by nlinarith
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hs))
    exact Prod.ext hx (by rw [he, he', hx])
  refine ⟨D, ?_, ?_⟩
  · intro e f hne
    dsimp only
    rw [seg e, seg f]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq
      exact samePoint e f p q (slopes e f hne p hp.1.2.2 hp.2.2.2) hp.1.2.2 hp.2.2.2 hq.1.2.2 hq.2.2.2
    · intro p hp
      exact crossing _ _ _ _ p hp.1 hp.2 (slopes e f hne p hp.1.2.2 hp.2.2.2)
    · rintro ⟨v, hv, hw⟩
      rw [Set.disjoint_left]
      intro p hp hq
      have hvp := samePoint e f p (pos v) (slopes e f hne p hp.2.2 hq.2.2) hp.2.2 hq.2.2 (vertexLine e v hv) (vertexLine f v hw)
      rw [hvp] at hp
      rw [hm e, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact (lt_irrefl _ hp.1)
      · exact (lt_irrefl _ hp.2.1)
  · intro C E e f hCE he hf
    have group (v : V) (K : (deleteVertices G S).ConnectedComponent)
        (h : v ∈ Subtype.val '' K.supp) : g v = (j K).val+1 := by
      obtain ⟨w, hw, rfl⟩ := h
      have hh := (SimpleGraph.ConnectedComponent.mem_supp_iff K w).mp hw
      dsimp [g]
      rw [dif_pos w.property]
      rw [show (deleteVertices G S).connectedComponentMk ⟨w.val, w.property⟩ = K from hh]
    have ea := group (A e) C (he _ (by rw [hm e]; simp))
    have eb := group (B e) C (he _ (by rw [hm e]; simp))
    have fa := group (A f) E (hf _ (by rw [hm f]; simp))
    have fb := group (B f) E (hf _ (by rw [hm f]; simp))
    have hj : (j C).val ≠ (j E).val := fun h => hCE (j.injective (Fin.ext h))
    rw [seg e, seg f, Set.disjoint_left]
    intro p hp hq
    rcases lt_or_gt_of_ne hj with h | h
    · have h' : b e < a f := hlt _ _ (by omega)
      exact (not_lt_of_ge (le_of_lt h')) (lt_trans hq.1 hp.2.1)
    · have h' : b f < a e := hlt _ _ (by omega)
      exact (not_lt_of_ge (le_of_lt h')) (lt_trans hp.1 hq.2.1)
