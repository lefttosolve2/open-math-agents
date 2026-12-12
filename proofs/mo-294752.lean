import OMAStatements.S_mo_294752

/-!
Color reversal, a polynomial sign test and the nonlinearity of the
finite square lattice by single-site deletion.
Lozio
-/

open Polynomial Set Filter Topology OMA.S_mo_294752

namespace Lozio294752

variable {L : ℕ}

lemma single (i : Site L) : clusters {i} = 1 := by
  let v : ↥({i} : Finset (Site L)) := ⟨i,by simp⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quot.mk _ v,?_⟩
  intro q
  refine Quot.inductionOn q (fun x => ?_)
  have hx : x = v := Subtype.ext (Finset.mem_singleton.mp x.property)
  rw [hx]

lemma empty : clusters (∅ : Finset (Site L)) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun q => Quot.inductionOn q (fun x => Finset.notMem_empty _ x.property)⟩

lemma full (hl : 2 ≤ L) : clusters (Finset.univ : Finset (Site L)) = 1 := by
  let a : Fin L := ⟨0,by omega⟩
  let z : ↥(Finset.univ : Finset (Site L)) := ⟨(a,a),by simp⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quot.mk _ z,?_⟩
  intro q
  refine Quot.inductionOn q (fun x => ?_)
  let y : ↥(Finset.univ : Finset (Site L)) := ⟨(x.val.1,a),by simp⟩
  trans Quot.mk _ y
  · exact Quot.sound (Or.inl ⟨rfl,fun _ _ => Finset.mem_univ _⟩)
  · exact Quot.sound (Or.inr ⟨rfl,fun _ _ => Finset.mem_univ _⟩)

lemma another (hl : 2 ≤ L) (i : Fin L) : ∃ j : Fin L, j ≠ i := by
  by_cases hi : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  · exact ⟨⟨0,by omega⟩,by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩

lemma delete (hl : 2 ≤ L) (p : Site L) :
    clusters ({p} : Finset (Site L))ᶜ = 1 := by
  obtain ⟨a,ha⟩ := another hl p.1
  obtain ⟨b,hb⟩ := another hl p.2
  let S := ({p} : Finset (Site L))ᶜ
  have row {u : Fin L} (h : u ≠ p.1) (v : Fin L) : (u,v) ∈ S := by
    exact Finset.mem_compl.mpr (fun e => h (congrArg Prod.fst (Finset.mem_singleton.mp e)))
  have col {v : Fin L} (h : v ≠ p.2) (u : Fin L) : (u,v) ∈ S := by
    exact Finset.mem_compl.mpr (fun e => h (congrArg Prod.snd (Finset.mem_singleton.mp e)))
  let z : ↥S := ⟨(a,b),row ha b⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quot.mk _ z,?_⟩
  intro q
  refine Quot.inductionOn q (fun x => ?_)
  by_cases hx : x.val.1 = p.1
  · have hy : x.val.2 ≠ p.2 := fun hh =>
      Finset.mem_compl.mp x.property (Finset.mem_singleton.mpr (Prod.ext hx hh))
    let y : ↥S := ⟨(a,x.val.2),col hy a⟩
    trans Quot.mk _ y
    · exact Quot.sound (Or.inr ⟨rfl,fun j _ => col hy j⟩)
    · exact Quot.sound (Or.inl ⟨rfl,fun j _ => row ha j⟩)
  · let y : ↥S := ⟨(x.val.1,b),row hx b⟩
    trans Quot.mk _ y
    · exact Quot.sound (Or.inl ⟨rfl,fun j _ => row hx j⟩)
    · exact Quot.sound (Or.inr ⟨rfl,fun j _ => col hb j⟩)

lemma poly (L : ℕ) (p : ℝ) : meanEuler L p = (eulerPoly L).eval p := by
  simp [meanEuler,eulerPoly,eval_finsetSum]

lemma reverse (L : ℕ) (p : ℝ) : meanEuler L (1-p) = -meanEuler L p := by
  unfold meanEuler
  rw [← Finset.sum_neg_distrib]
  let e : Finset (Site L) ≃ Finset (Site L) := ⟨compl,compl,compl_compl,compl_compl⟩
  refine Fintype.sum_equiv e _ _ (fun s => ?_)
  simp only [e,Equiv.coe_fn_mk,compl_compl]
  rw [show (1:ℝ)-(1-p) = p by ring]
  ring

lemma eval_zero (hl : 2 ≤ L) : (eulerPoly L).eval 0 = -1 := by
  rw [← poly,meanEuler,Finset.sum_eq_single ∅]
  · simp [empty,full hl]
  · intro s _ h
    simp [h]
  · simp

lemma deriv_zero (hl : 2 ≤ L) : (derivative (eulerPoly L)).eval 0 = (L:ℝ)^2 := by
  rw [eulerPoly,derivative_sum,eval_finsetSum,Finset.sum_eq_single ∅]
  · simp [empty,full hl,derivative_pow,Site,pow_two]
  · intro s _ h
    by_cases h1 : s.card = 1
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
      simp [single,delete hl]
    · have h0 : s.card ≠ 0 := by simpa using h
      have h2 : s.card - 1 ≠ 0 := by omega
      simp [derivative_mul,derivative_pow,zero_pow h2,zero_pow h0]
  · simp

lemma nonlinear (hl : 2 ≤ L) : curvature L ≠ 0 := by
  intro h
  have hD := eq_C_of_derivative_eq_zero h
  have he : derivative (eulerPoly L) = C ((L:ℝ)^2) := by
    rw [← deriv_zero hl,hD,eval_C]
  have hlin : derivative (eulerPoly L - C ((L:ℝ)^2) * X) = 0 := by
    simp [derivative_mul,he]
  have hconst := eq_C_of_derivative_eq_zero hlin
  have hz := congrArg (eval (0:ℝ)) hconst
  have h1 := congrArg (eval (1:ℝ)) hconst
  have e1 : (eulerPoly L).eval 1 = 1 := by
    have := reverse L 0
    rw [sub_zero,poly,poly,eval_zero hl] at this
    norm_num at this
    exact this
  simp only [eval_sub,eval_mul,eval_C,eval_X,e1,eval_zero hl] at hz h1
  have ll : (2:ℝ) ≤ L := by exact_mod_cast hl
  nlinarith

lemma second (L : ℕ) (p : ℝ) :
    deriv (deriv (meanEuler L)) p = (curvature L).eval p := by
  have he : deriv (meanEuler L) = fun t => (derivative (eulerPoly L)).eval t := by
    rw [funext (poly L)]
    funext t
    exact (eulerPoly L).deriv
  rw [he]
  exact (derivative (eulerPoly L)).deriv

lemma reflect (L : ℕ) (p : ℝ) :
    (curvature L).eval (1-p) = -(curvature L).eval p := by
  have he : (eulerPoly L).comp (1-X) = -eulerPoly L := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro x _
    simp [eval_comp,← poly,reverse]
  have h1 := congrArg (derivative (R := ℝ)) he
  simp [derivative_comp] at h1
  have h2 := congrArg (derivative (R := ℝ)) h1
  simp [derivative_comp] at h2
  have h := congrArg (eval p) h2
  simp only [eval_neg,eval_comp,eval_sub,eval_X,eval_one] at h
  unfold curvature
  linarith

lemma signs (P : ℝ[X]) (hP : P ≠ 0) (p : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (P.eval (p-h) * P.eval (p+h) < 0 ∧ Odd (rootMultiplicity p P)) ∨
      (0 < P.eval (p-h) * P.eval (p+h) ∧ ¬Odd (rootMultiplicity p P)) := by
  obtain ⟨Q,hQ,hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP p
  have hne : Q.eval p ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hc : Continuous (fun h => Q.eval (p-h) * Q.eval (p+h)) :=
    (Q.continuous.comp (continuous_const.sub continuous_id)).mul
      (Q.continuous.comp (continuous_const.add continuous_id))
  have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < Q.eval (p-h) * Q.eval (p+h) :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt hc.continuousAt
        (by simpa only [sub_zero,add_zero] using mul_self_pos.mpr hne))
  filter_upwards [hs,self_mem_nhdsWithin] with h hh hpos
  have hp : 0 < h := hpos
  let m := rootMultiplicity p P
  have hpow : 0 < h^m * h^m * (Q.eval (p-h) * Q.eval (p+h)) :=
    mul_pos (mul_pos (pow_pos hp _) (pow_pos hp _)) hh
  have eq : P.eval (p-h) * P.eval (p+h) =
      (-h)^m * h^m * (Q.eval (p-h) * Q.eval (p+h)) := by
    conv_lhs => rw [hQ]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_right_comm,
      sub_self,zero_sub,add_sub_cancel_left]
    ring
  rw [eq]
  rcases Nat.even_or_odd m with hm | hm
  · right
    rw [hm.neg_pow]
    exact ⟨hpow,fun h => Nat.not_even_iff_odd.mpr h hm⟩
  · left
    rw [hm.neg_pow,neg_mul,neg_mul]
    exact ⟨neg_neg_of_pos hpow,hm⟩

lemma criterion (L : ℕ) (p : ℝ) :
    inflects L p ↔ p ∈ Ioo (0:ℝ) 1 ∧ Odd (rootMultiplicity p (curvature L)) := by
  simp only [inflects,second]
  refine and_congr_right (fun _ => ?_)
  by_cases hz : curvature L = 0
  · simp [hz, Filter.NeBot.ne]
  constructor
  · intro h
    obtain ⟨h',hl,hr⟩ := (h.and (signs _ hz p)).exists
    exact hr.elim (fun v => v.2) (fun v => (hl.not_ge v.1.le).elim)
  · intro h
    exact (signs _ hz p).mono (fun _ v => v.elim (fun w => w.1) (fun w => (w.2 h).elim))

lemma reflection (L : ℕ) (p : ℝ) : inflects L (1-p) ↔ inflects L p := by
  simp only [inflects,second]
  have hmem : 1-p ∈ Ioo (0:ℝ) 1 ↔ p ∈ Ioo (0:ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [hmem]
  have he (h : ℝ) :
      (curvature L).eval (1-p-h) * (curvature L).eval (1-p+h) =
      (curvature L).eval (p-h) * (curvature L).eval (p+h) := by
    rw [show 1-p-h = 1-(p+h) by ring, show 1-p+h = 1-(p-h) by ring,reflect,reflect]
    ring
  simp_rw [he]

lemma center (hl : 2 ≤ L) : inflects L (1/2) := by
  refine ⟨by norm_num,?_⟩
  filter_upwards [signs _ (nonlinear hl) (1/2)] with h hh
  rw [second,second]
  rcases hh with hh | hh
  · exact hh.1
  · have eq := reflect L (1/2+h)
    rw [show 1-(1/2+h) = 1/2-h by ring] at eq
    have := hh.1
    rw [eq] at this
    nlinarith [sq_nonneg ((curvature L).eval (1/2+h))]

end Lozio294752

open Lozio294752

theorem OMA.solution : type_of% @OMA.S_mo_294752.main := by
  intro L
  exact ⟨poly L, reverse L, criterion L, reflection L, fun h => ⟨nonlinear h,center h⟩⟩
