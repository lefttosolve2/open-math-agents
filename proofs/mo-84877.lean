import OMAStatements.S_mo_84877

namespace OMA.S_mo_84877

open Quaternion MvPolynomial Matrix
abbrev Q := Quaternion ℝ

noncomputable instance : Group S3 where
  one := ⟨1, map_one _⟩
  mul a b := ⟨a.val * b.val, by rw [map_mul, a.property, b.property, mul_one]⟩
  inv a := ⟨star a.val, by simpa using a.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (by
    change star a.val * a.val = 1
    rw [Quaternion.star_mul_self, a.property, Quaternion.coe_one])

@[simp] lemma val_one : (1 : S3).val = 1 := rfl
@[simp] lemma val_mul (a b : S3) : (a*b).val = a.val*b.val := rfl
@[simp] lemma val_inv (a : S3) : (a⁻¹).val = star a.val := rfl

noncomputable def cst (a : S3) : S3 → S3 := fun _ => a
noncomputable def W : Subgroup (S3 → S3) := Subgroup.closure (Set.range cst ∪ {id})

lemma cst_W (a : S3) : cst a ∈ W := Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
lemma id_W : (id : S3 → S3) ∈ W := Subgroup.subset_closure (Or.inr rfl)

noncomputable def dotQ (a b : Q) : ℝ := a.re*b.re + a.imI*b.imI + a.imJ*b.imJ + a.imK*b.imK

lemma diff_sq (a b : Q) : normSq (a - b) = normSq a + normSq b - 2 * dotQ a b := by
  simp [Quaternion.normSq_def', dotQ]
  ring

lemma iso_dot (f : S3 → S3) (hf : Isometry f) (a b : S3) : dotQ (f a).val (f b).val = dotQ a.val b.val := by
  have h := hf.dist_eq a b
  change dist (f a).val (f b).val = dist a.val b.val at h
  simp only [dist_eq_norm] at h
  have h₂ : normSq ((f a).val - (f b).val) = normSq (a.val - b.val) := by
    rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, h]
  rw [diff_sq, diff_sq, (f a).property, (f b).property, a.property, b.property] at h₂
  linarith

noncomputable def anti (x : S3) : S3 := ⟨-x.val, by simpa using x.property⟩
noncomputable def reflS (u x : S3) : S3 := anti u * x⁻¹ * u

lemma unit_norm (x : S3) : ‖x.val‖ = 1 := by
  have h := x.property
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg x.val]

lemma refl_formula (u x : S3) : (reflS u x).val = x.val - (2 * dotQ u.val x.val) • u.val := by
  have h : u.val * star x.val + x.val * star u.val = ((2 * dotQ u.val x.val : ℝ) : Q) := by
    ext <;> simp [dotQ, re_mul, imI_mul, imJ_mul, imK_mul] <;> ring
  have h' := congrArg (fun z : Q => z * u.val) h
  have hu : star u.val * u.val = 1 := by rw [Quaternion.star_mul_self, u.property, Quaternion.coe_one]
  simp only [add_mul, mul_assoc, hu, mul_one, Quaternion.coe_mul_eq_smul] at h'
  change (-u.val) * star x.val * u.val = _
  rw [neg_mul, neg_mul, mul_assoc, ← h']
  abel

lemma refl_isometry (u : S3) : Isometry (reflS u) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist ((-u.val) * star x.val * u.val) ((-u.val) * star y.val * u.val) = dist x.val y.val
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_neg, ← star_sub, Quaternion.norm_star]
  simp [unit_norm u]

lemma refl_fix (u x : S3) (h : dotQ u.val x.val = 0) : reflS u x = x := by
  apply Subtype.ext
  simp [refl_formula, h]

lemma refl_invol (u x : S3) : reflS u (reflS u x) = x := by
  apply Subtype.ext
  change (-u.val) * star ((-u.val) * star x.val * u.val) * u.val = x.val
  simp only [star_mul, star_star, star_neg, mul_neg, neg_mul, neg_neg]
  have h₁ : u.val * star u.val = 1 := by rw [Quaternion.self_mul_star, u.property, Quaternion.coe_one]
  have h₂ : star u.val * u.val = 1 := by rw [Quaternion.star_mul_self, u.property, Quaternion.coe_one]
  calc
    _ = (u.val * star u.val) * x.val * (star u.val * u.val) := by simp only [mul_assoc]
    _ = _ := by rw [h₁,h₂,one_mul,mul_one]

noncomputable def basisVal (i : Fin 4) : Q :=
  ⟨if i.val = 0 then 1 else 0, if i.val = 1 then 1 else 0,
   if i.val = 2 then 1 else 0, if i.val = 3 then 1 else 0⟩

noncomputable def basisQ (i : Fin 4) : S3 :=
  ⟨basisVal i, by rw [Quaternion.normSq_def']; fin_cases i <;> norm_num [basisVal]⟩

lemma iso_W_aux (s : Finset (Fin 4)) (f : S3 → S3) (hf : Isometry f)
    (hs : ∀ i ∉ s, f (basisQ i) = basisQ i) : f ∈ W := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h (i : Fin 4) := hs i (by simp)
    have H : f = id := by
      funext x
      have hdot (i : Fin 4) := iso_dot f hf (basisQ i) x
      simp only [h] at hdot
      apply Subtype.ext
      ext
      · simpa [basisQ, basisVal, dotQ] using hdot 0
      · simpa [basisQ, basisVal, dotQ] using hdot 1
      · simpa [basisQ, basisVal, dotQ] using hdot 2
      · simpa [basisQ, basisVal, dotQ] using hdot 3
    rw [H]
    exact id_W
  | insert i s hi ih =>
    by_cases hx : f (basisQ i) = basisQ i
    · apply ih f hf
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using hx
      · exact hs j (by simp [hji, hj])
    · let x := basisQ i
      let d : Q := (f x).val - x.val
      have hd : d ≠ 0 := fun hh => hx (Subtype.ext (sub_eq_zero.mp hh))
      have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
      let u : S3 := ⟨‖d‖⁻¹ • d, by
        rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
        field_simp⟩
      let g := reflS u ∘ f
      have h_align : g x = x := by
        apply Subtype.ext
        change (reflS u (f x)).val = x.val
        rw [refl_formula]
        have hp : 2 * dotQ d (f x).val = ‖d‖ * ‖d‖ := by
          rw [← Quaternion.normSq_eq_norm_mul_self, diff_sq, (f x).property, x.property]
          have hv := (f x).property
          rw [Quaternion.normSq_def'] at hv
          simp only [d, dotQ, re_sub, imI_sub, imJ_sub, imK_sub]
          linarith only [hv]
        have hm : 2 * dotQ u.val (f x).val = ‖d‖ := by
          change 2 * dotQ (‖d‖⁻¹ • d) (f x).val = _
          have ht : 2 * dotQ (‖d‖⁻¹ • d) (f x).val = ‖d‖⁻¹ * (2 * dotQ d (f x).val) := by
            simp [dotQ, re_smul, imI_smul, imJ_smul, imK_smul]
            ring
          rw [ht, hp, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
        rw [hm]
        change (f x).val - ‖d‖ • (‖d‖⁻¹ • d) = _
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
        simp [d]
      have hg : g ∈ W := by
        apply ih g ((refl_isometry u).comp hf)
        intro j hj
        by_cases hji : j = i
        · simpa [hji, x] using h_align
        · have he := hs j (by simp [hji, hj])
          change reflS u (f (basisQ j)) = _
          rw [he]
          apply refl_fix
          have hdot := iso_dot f hf x (basisQ j)
          rw [he] at hdot
          change dotQ (‖d‖⁻¹ • ((f x).val - x.val)) (basisQ j).val = 0
          have hlin (r : ℝ) (a b c : Q) : dotQ (r • (a-b)) c = r * (dotQ a c - dotQ b c) := by
            simp [dotQ, re_smul, imI_smul, imJ_smul, imK_smul]
            ring
          rw [hlin, hdot, sub_self, mul_zero]
      have eq_f : f = cst (anti u) * g⁻¹ * cst u := by
        funext y
        exact (refl_invol u (f y)).symm
      rw [eq_f]
      exact W.mul_mem (W.mul_mem (cst_W _) (W.inv_mem hg)) (cst_W _)

lemma iso_W (f : S3 → S3) (hf : Isometry f) : f ∈ W :=
  iso_W_aux Finset.univ f hf (by simp)

lemma F_W (f : S3 → S3) (hf : f ∈ F) : f ∈ W := by
  apply Set.mem_sInter.mp hf (W : Set (S3 → S3))
  refine ⟨cst_W, id_W, iso_W, ?_⟩
  intro f g hf hg
  refine ⟨W.inv_mem hf, ?_, W.mul_mem hf hg⟩
  change f ∘ g ∈ W
  induction hf using Subgroup.closure_induction with
  | mem f h =>
    rcases h with ⟨a, rfl⟩ | h
    · exact cst_W _
    · rw [Set.mem_singleton_iff.mp h]
      exact hg
  | one => exact W.one_mem
  | mul f f' _ _ h₁ h₂ => exact W.mul_mem h₁ h₂
  | inv f _ h => exact W.inv_mem h

abbrev Letters := List (S3 × Bool)

noncomputable def powS (b : Bool) (x : S3) : S3 := if b then x⁻¹ else x
noncomputable def word : Letters → S3 → S3 → S3
  | [], c, _ => c
  | (a,b)::l, c, x => a * powS b x * word l c x

noncomputable def prefixW (c : S3) : Letters → Letters
  | [] => []
  | (a,b)::l => (c*a,b)::l

lemma prefix_length (c : S3) (l : Letters) : (prefixW c l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => rcases a with ⟨a,b⟩; rfl

lemma prefix_word (c : S3) (l : Letters) (d x : S3) :
    c * word l d x = word (prefixW c l) (if l.isEmpty then c*d else d) x := by
  cases l with
  | nil => rfl
  | cons a l => rcases a with ⟨a,b⟩; simp [prefixW, word, mul_assoc]

lemma word_append (l r : Letters) (c x : S3) :
    word (l ++ r) c x = word l (word r c x) x := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨a,b⟩; simp [word, ih]

lemma word_mul (l r : Letters) (c d : S3) : ∃ l' c',
    ∀ x, word l c x * word r d x = word l' c' x := by
  refine ⟨l ++ prefixW c r, if r.isEmpty then c*d else d, ?_⟩
  intro x
  rw [word_append, ← prefix_word]
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨a,b⟩; simp [word, ← ih, mul_assoc]

lemma word_inv (l : Letters) (c : S3) : ∃ l' c', ∀ x, (word l c x)⁻¹ = word l' c' x := by
  induction l with
  | nil => exact ⟨[], c⁻¹, fun _ => rfl⟩
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    obtain ⟨l', c', h⟩ := ih
    obtain ⟨r, d, hr⟩ := word_mul l' [(1, !b)] c' a⁻¹
    refine ⟨r,d,fun x => ?_⟩
    rw [← hr, ← h]
    cases b <;> simp [word, powS, mul_assoc]

lemma W_word (f : S3 → S3) (hf : f ∈ W) : ∃ l c, ∀ x, f x = word l c x := by
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a,rfl⟩ | hf
    · exact ⟨[], a, fun _ => rfl⟩
    · rw [Set.mem_singleton_iff.mp hf]
      exact ⟨[(1,false)], 1, fun x => by simp [word,powS]⟩
  | one => exact ⟨[],1,fun _ => rfl⟩
  | mul f g _ _ h₁ h₂ =>
    obtain ⟨l,c,hl⟩ := h₁
    obtain ⟨r,d,hr⟩ := h₂
    obtain ⟨s,e,he⟩ := word_mul l r c d
    exact ⟨s,e,fun x => by change f x * g x = _; rw [hl,hr,he]⟩
  | inv f _ h =>
    obtain ⟨l,c,hl⟩ := h
    obtain ⟨r,d,hr⟩ := word_inv l c
    exact ⟨r,d,fun x => by change (f x)⁻¹ = _; rw [hl,hr]⟩

def reduced : Letters → Prop
  | (_, b)::(c,d)::l => (b=d ∨ c.val ≠ (c.val.re : Q)) ∧ reduced ((c,d)::l)
  | _ => True

lemma centralS (a : S3) (ha : a.val = (a.val.re : Q)) (b : S3) : a*b=b*a := by
  apply Subtype.ext
  change a.val*b.val=b.val*a.val
  conv_lhs => rw [ha]
  conv_rhs => rw [ha]
  exact Quaternion.coe_commutes _ _

lemma word_shorten (l : Letters) (c : S3) (h : ¬ reduced l) :
    ∃ r d, r.length < l.length ∧ ∀ x, word l c x = word r d x := by
  induction l with
  | nil => exact (h trivial).elim
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    cases l with
    | nil => exact (h trivial).elim
    | cons e l =>
      rcases e with ⟨e,s⟩
      by_cases ht : reduced ((e,s)::l)
      · have hb : b ≠ s := fun he => h ⟨Or.inl he,ht⟩
        have he : e.val = (e.val.re : Q) := not_not.mp (fun he => h ⟨Or.inr he,ht⟩)
        refine ⟨prefixW (a*e) l, if l.isEmpty then (a*e)*c else c, ?_, ?_⟩
        · rw [prefix_length]; simp
        · intro x
          rw [← prefix_word]
          have hc := centralS e he (powS b x)
          have hprod : powS b x * powS s x = 1 := by
            cases b <;> cases s <;> simp_all [powS]
          simp only [word, mul_assoc]
          rw [← mul_assoc (powS b x), ← hc, mul_assoc e, ← mul_assoc (powS b x), hprod, one_mul]
      · obtain ⟨r,d,hr,he⟩ := ih ht
        exact ⟨(a,b)::r,d,by simpa using hr,fun x => by
          change a * powS b x * word ((e,s)::l) c x = a * powS b x * word r d x
          rw [he]⟩

lemma W_reduced (f : S3 → S3) (hf : f ∈ W) : ∃ l c, reduced l ∧ ∀ x, f x = word l c x := by
  classical
  have h : ∃ n : ℕ, ∃ l : Letters, ∃ c, l.length = n ∧ ∀ x, f x = word l c x := by
    obtain ⟨l,c,h⟩ := W_word f hf
    exact ⟨l.length,l,c,rfl,h⟩
  obtain ⟨l,c,hl,he⟩ := Nat.find_spec h
  refine ⟨l,c,?_,he⟩
  by_contra hn
  obtain ⟨r,d,hr,hd⟩ := word_shorten l c hn
  have hh := Nat.find_min' h (show ∃ l : Letters, ∃ c, l.length = r.length ∧ ∀ x, f x = word l c x from
    ⟨r,d,rfl,fun x => (he x).trans (hd x)⟩)
  omega

noncomputable def kap : ℝ := Real.sqrt 8
lemma kap_sq : kap ^ 2 = 8 := Real.sq_sqrt (by norm_num)
lemma kap_ne : kap ≠ 0 := by intro h; have hh := kap_sq; rw [h] at hh; norm_num at hh

def badQ {R : Type*} [CommRing R] (k : R) (q : Quaternion R) : Quaternion R :=
  let n := normSq q
  let s := q.re^2 + q.imI^2
  let a := q.re^3 - 3*q.re*q.imI^2
  let b := 3*q.re^2*q.imI - q.imI^3
  ⟨n^2-2*s^2, 2*n*s-2*s^2, k*(a*q.imJ-b*q.imK), k*(a*q.imK+b*q.imJ)⟩

lemma bad_norm (q : Q) : normSq (badQ kap q) = (normSq q)^4 := by
  rw [Quaternion.normSq_def' (badQ kap q)]
  simp only [badQ]
  rw [Quaternion.normSq_def' q]
  linear_combination (q.re^2+q.imI^2)^3*(q.imJ^2+q.imK^2)*kap_sq

noncomputable def bad (x : S3) : S3 := ⟨badQ kap x.val, by rw [bad_norm,x.property,one_pow]⟩

def qmap {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) : Quaternion T :=
  ⟨e q.re, e q.imI, e q.imJ, e q.imK⟩

@[simp] lemma qm_re {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) : (qmap e q).re = e q.re := rfl
@[simp] lemma qm_i {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) : (qmap e q).imI = e q.imI := rfl
@[simp] lemma qm_j {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) : (qmap e q).imJ = e q.imJ := rfl
@[simp] lemma qm_k {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) : (qmap e q).imK = e q.imK := rfl

@[simp] lemma qmap_mul {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (p q : Quaternion R) :
    qmap e (p*q) = qmap e p * qmap e q := by
  ext1 <;> simp only [qm_re,qm_i,qm_j,qm_k,re_mul,imI_mul,imJ_mul,imK_mul,map_sub,map_add,map_mul]

@[simp] lemma qmap_star {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) :
    qmap e (star q) = star (qmap e q) := by
  ext1 <;> simp only [qm_re,qm_i,qm_j,qm_k,re_star,imI_star,imJ_star,imK_star,map_neg]

@[simp] lemma qmap_norm {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (q : Quaternion R) :
    e (normSq q) = normSq (qmap e q) := by simp only [normSq_def',map_add,map_pow,qm_re,qm_i,qm_j,qm_k]

@[simp] lemma qmap_id {R : Type*} [CommRing R] (q : Quaternion R) : qmap (RingHom.id R) q = q := by
  ext1 <;> rfl

@[simp] lemma qmap_smul {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (r : R) (q : Quaternion R) :
    qmap e (r • q) = e r • qmap e q := by
  ext1 <;> simp only [qm_re,qm_i,qm_j,qm_k,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul,map_mul]

@[simp] lemma qmap_bad {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T) (k : R) (q : Quaternion R) :
    qmap e (badQ k q) = badQ (e k) (qmap e q) := by
  have h := qmap_norm e q
  ext1 <;> dsimp only [qmap,badQ] at h ⊢ <;>
    simp only [← h, map_sub,map_mul,map_pow,map_ofNat,map_add]

lemma bad_scale {R : Type*} [CommRing R] (k r : R) (q : Quaternion R) :
    badQ k (r • q) = r^4 • badQ k q := by
  ext1 <;> first | rw [re_smul] | rw [imI_smul] | rw [imJ_smul] | rw [imK_smul]
  all_goals simp [badQ, normSq_smul,re_smul,imI_smul,imJ_smul,imK_smul] <;> ring

abbrev RP := MvPolynomial (Fin 4) ℝ
noncomputable def varsQ : Quaternion RP := ⟨X 0,X 1,X 2,X 3⟩

def coordsQ {R : Type*} [CommRing R] (q : Quaternion R) : Fin 4 → R := ![q.re,q.imI,q.imJ,q.imK]

lemma eval_vars (v : Fin 4 → ℝ) : qmap (eval v) varsQ = ⟨v 0, v 1, v 2,v 3⟩ := by
  ext1 <;> simp only [qm_re,qm_i,qm_j,qm_k] <;> simp [varsQ]

lemma eval_vars_coord (q : Q) : qmap (eval (coordinates q)) varsQ = q := by
  rw [eval_vars]
  rfl

lemma bad_poly : IsPolynomial bad := by
  refine ⟨coordsQ (badQ (C kap) varsQ), fun x i => ?_⟩
  have h : qmap (eval (coordinates x.val)) (badQ (C kap) varsQ) = (bad x).val := by
    rw [qmap_bad, eval_C, eval_vars_coord]
    rfl
  have hh := congrArg (fun q : Q => coordsQ q i) h
  fin_cases i <;> exact hh

def powQ {R : Type*} [CommRing R] (b : Bool) (q : Quaternion R) : Quaternion R :=
  if b then star q else q

noncomputable def wordR {R : Type*} [CommRing R] (e : ℝ →+* R) : Letters → S3 → Quaternion R → Quaternion R
  | [], c, _ => qmap e c.val
  | (a,b)::l, c, q => qmap e a.val * powQ b q * wordR e l c q

lemma word_val (l : Letters) (c x : S3) : (word l c x).val = wordR (RingHom.id ℝ) l c x.val := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨a,b⟩; cases b <;> simp [word,wordR,powS,powQ,ih]

lemma qmap_comp {R T U : Type*} [CommRing R] [CommRing T] [CommRing U]
    (e : R →+* T) (f : T →+* U) (q : Quaternion R) : qmap f (qmap e q) = qmap (f.comp e) q := rfl

lemma qmap_word {R T : Type*} [CommRing R] [CommRing T] (e : ℝ →+* R) (f : R →+* T)
    (l : Letters) (c : S3) (q : Quaternion R) :
    qmap f (wordR e l c q) = wordR (f.comp e) l c (qmap f q) := by
  induction l with
  | nil => exact qmap_comp e f c.val
  | cons a l ih => rcases a with ⟨a,b⟩; cases b <;> simp [wordR, powQ, ih, qmap_comp]

lemma word_scale {R : Type*} [CommRing R] (e : ℝ →+* R) (l : Letters) (c : S3) (r : R) (q : Quaternion R) :
    wordR e l c (r • q) = r^l.length • wordR e l c q := by
  induction l with
  | nil => simp [wordR]
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    have hs : powQ b (r • q) = r • powQ b q := by cases b <;> simp [powQ,Quaternion.star_smul]
    simp only [wordR,hs,ih,List.length_cons,pow_succ]
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]

lemma word_even (l : Letters) (c : S3)
    (h : ∀ x : S3, badQ kap x.val = wordR (RingHom.id ℝ) l c x.val) : Even l.length := by
  let p : S3 := ⟨1,map_one _⟩
  let m : S3 := ⟨(-1 : ℝ) • (1 : Q),by rw [normSq_smul,map_one]; norm_num⟩
  have hm := h m
  change badQ kap ((-1 : ℝ) • (1 : Q)) = wordR (RingHom.id ℝ) l c ((-1 : ℝ) • (1 : Q)) at hm
  have he := h p
  change badQ kap (1 : Q) = wordR (RingHom.id ℝ) l c 1 at he
  rw [bad_scale,word_scale, ← he] at hm
  have hx := congrArg QuaternionAlgebra.re hm
  rw [Quaternion.re_smul,Quaternion.re_smul] at hx
  have hp : (badQ kap (1 : Q)).re = -1 := by norm_num [badQ]
  change (-1 : ℝ)^4 * (badQ kap 1).re = (-1 : ℝ)^l.length * (badQ kap 1).re at hx
  rw [hp] at hx
  exact (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp (by linarith)

lemma word_hom_real (l : Letters) (c : S3) (k : ℕ) (hk : l.length = 2*k)
    (h : ∀ x : S3, badQ kap x.val = wordR (RingHom.id ℝ) l c x.val) (q : Q) :
    (normSq q)^(2-k) • wordR (RingHom.id ℝ) l c q = (normSq q)^(k-2) • badQ kap q := by
  by_cases hq : q = 0
  · subst q
    have hz : badQ kap (0 : Q) = 0 := by ext1 <;> norm_num [badQ]
    rw [hz,smul_zero]
    cases l with
    | nil => have h0 : k = 0 := by simp at hk; omega
             subst k
             simp
    | cons a l => rcases a with ⟨a,b⟩; cases b <;> simp [wordR,powQ]
  · let r : ℝ := ‖q‖
    have hr : r ≠ 0 := norm_ne_zero_iff.mpr hq
    let x : S3 := ⟨r⁻¹ • q, by
      rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
      change r⁻¹^2 * (r*r) = 1
      field_simp⟩
    have hx : r • x.val = q := by change r • (r⁻¹ • q) = q; rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    have hn : normSq q = r^2 := by rw [Quaternion.normSq_eq_norm_mul_self,pow_two]
    rw [hn, ← hx,word_scale,bad_scale, ← h x,smul_smul,smul_smul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 2
    omega

lemma word_hom (l : Letters) (c : S3) (k : ℕ) (hk : l.length = 2*k)
    (h : ∀ x : S3, badQ kap x.val = wordR (RingHom.id ℝ) l c x.val)
    {R : Type*} [CommRing R] (e : ℝ →+* R) (q : Quaternion R) :
    (normSq q)^(2-k) • wordR e l c q = (normSq q)^(k-2) • badQ (e kap) q := by
  let p := (normSq varsQ)^(2-k) • wordR (C : ℝ →+* RP) l c varsQ
  let p' := (normSq varsQ)^(k-2) • badQ (C kap) varsQ
  have he (v : Fin 4 → ℝ) : qmap (eval v) p = qmap (eval v) p' := by
    have hp : (eval v).comp (C : ℝ →+* RP) = RingHom.id ℝ := by ext r; simp
    simp only [p,p',qmap_smul,map_pow,qmap_norm,qmap_bad,qmap_word,hp,eval_C]
    exact word_hom_real l c k hk h _
  have hpol : p = p' := by
    ext1 <;> apply MvPolynomial.funext <;> intro v
    · exact congrArg QuaternionAlgebra.re (he v)
    · exact congrArg QuaternionAlgebra.imI (he v)
    · exact congrArg QuaternionAlgebra.imJ (he v)
    · exact congrArg QuaternionAlgebra.imK (he v)
  let ev := eval₂Hom e (coordsQ q)
  have hq' : qmap ev varsQ = q := by
    ext1 <;> simp only [qm_re,qm_i,qm_j,qm_k] <;> simp [varsQ,ev,coordsQ]
  have he' : ev.comp (C : ℝ →+* RP) = e := by ext r; simp [ev]
  have hh := congrArg (qmap ev) hpol
  simpa only [p,p',qmap_smul,map_pow,qmap_norm,qmap_bad,qmap_word,hq',he',ev,eval₂Hom_C] using hh

abbrev CP := MvPolynomial (Fin 2) ℂ

def qMat {R : Type*} [CommRing R] (i : R) (q : Quaternion R) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re+i*q.imI, q.imJ+i*q.imK; -q.imJ+i*q.imK, q.re-i*q.imI]

lemma qMat_mul {R : Type*} [CommRing R] (i : R) (hi : i*i = -1) (p q : Quaternion R) :
    qMat i (p*q) = qMat i p * qMat i q := by
  apply Matrix.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [qMat,Matrix.mul_apply,Fin.sum_univ_two,re_mul,imI_mul,imJ_mul,imK_mul]
  · linear_combination -(p.imI*q.imI+p.imK*q.imK)*hi
  · linear_combination -(p.imI*q.imK-p.imK*q.imI)*hi
  · linear_combination -(p.imK*q.imI-p.imI*q.imK)*hi
  · linear_combination -(p.imI*q.imI+p.imK*q.imK)*hi

lemma qMat_det {R : Type*} [CommRing R] (i : R) (hi : i*i = -1) (p : Quaternion R) :
    qMat i p 0 0 * qMat i p 1 1 - qMat i p 0 1 * qMat i p 1 0 = normSq p := by
  simp [qMat,normSq_def']
  linear_combination -(p.imI^2+p.imK^2)*hi

lemma qMat_star {R : Type*} [CommRing R] (i : R) (q : Quaternion R) :
    qMat i (star q) = !![qMat i q 1 1, -qMat i q 0 1; -qMat i q 1 0, qMat i q 0 0] := by
  apply Matrix.ext
  intro j k
  fin_cases j <;> fin_cases k <;> simp [qMat] <;> ring

noncomputable def iP : CP := C Complex.I
lemma iP_sq : iP * iP = -1 := by rw [iP, ← map_mul, Complex.I_mul_I, map_neg, map_one]
noncomputable def eP : ℝ →+* CP := C.comp Complex.ofRealHom
noncomputable def aa : CP := X 0
noncomputable def bb : CP := X 1
noncomputable def kp : CP := C (1/2)
lemma kp_two : 2 * kp = 1 := by rw [kp, ← map_ofNat C 2, ← map_mul]; norm_num

noncomputable def nullQ : Quaternion CP :=
  ⟨kp*(1+aa*bb), -(kp*iP)*(1-aa*bb), kp*(bb-aa), -(kp*iP)*(bb+aa)⟩

lemma null_mat : qMat iP nullQ = !![1,bb;aa,aa*bb] := by
  apply Matrix.ext
  intro j k
  fin_cases j <;> fin_cases k <;> simp [qMat,nullQ]
  · linear_combination -(kp*(1-aa*bb))*iP_sq + kp_two
  · linear_combination -(kp*(bb+aa))*iP_sq + bb*kp_two
  · linear_combination -(kp*(bb+aa))*iP_sq + aa*kp_two
  · linear_combination (kp*(1-aa*bb))*iP_sq + aa*bb*kp_two

lemma null_norm : normSq nullQ = 0 := by
  rw [← qMat_det iP iP_sq, null_mat]
  simp [mul_comm]

noncomputable def cm (c : S3) : Matrix (Fin 2) (Fin 2) CP := qMat iP (qmap eP c.val)
noncomputable def cm0 (c : S3) : Matrix (Fin 2) (Fin 2) ℂ := qMat Complex.I (qmap Complex.ofRealHom c.val)

lemma cm0_det (c : S3) : cm0 c 0 0 * cm0 c 1 1 - cm0 c 0 1 * cm0 c 1 0 = 1 := by
  unfold cm0
  rw [qMat_det _ Complex.I_mul_I, ← qmap_norm, c.property, map_one]

lemma cm_inv (c : S3) : cm c * cm c⁻¹ = 1 := by
  unfold cm
  rw [← qMat_mul _ iP_sq, ← qmap_mul, ← val_mul, mul_inv_cancel, val_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qMat]

def vu {R : Type*} [CommRing R] (s : Bool) (a b : R) : Fin 2 → R := if s then ![b,-1] else ![1,a]
def vv {R : Type*} [CommRing R] (s : Bool) (a b : R) : Fin 2 → R := if s then ![a,-1] else ![1,b]

noncomputable def edge (s t : Bool) (c : S3) : CP := vv s aa bb ⬝ᵥ (cm c *ᵥ vu t aa bb)

lemma edge_eval (s t : Bool) (c : S3) (a b : ℂ) :
    eval ![a,b] (edge s t c) = vv s a b ⬝ᵥ (cm0 c *ᵥ vu t a b) := by
  cases s <;> cases t <;>
    simp [edge,vv,vu,cm,cm0,qMat,eP,iP,aa,bb,dotProduct,Matrix.mulVec,Fin.sum_univ_two]

lemma scalar_of_cm0 (c : S3) (h₁ : cm0 c 0 1 = 0) (h₂ : cm0 c 0 0 = cm0 c 1 1) :
    c.val = (c.val.re : Q) := by
  have hj := congrArg Complex.re h₁
  have hk := congrArg Complex.im h₁
  have hi := congrArg Complex.im h₂
  simp [cm0,qMat,Complex.mul_re,Complex.mul_im] at hj hk hi
  ext1 <;> simp [hj,hk] <;> linarith

lemma edge_ne (s t : Bool) (c : S3) (hc : s = t ∨ c.val ≠ (c.val.re : Q)) : edge s t c ≠ 0 := by
  intro h
  have hh (a b : ℂ) := edge_eval s t c a b
  simp only [h,map_zero] at hh
  have hd := cm0_det c
  cases s <;> cases t
  · have h0 := hh 0 0
    have h1 := hh 1 0
    simp [vv,vu,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    rw [← h0, zero_add] at h1
    rw [← h0, ← h1] at hd
    norm_num at hd
  · have h0 := hh 0 0
    have h1 := hh 0 1
    have hm := hh 0 (-1)
    simp [vv,vu,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1 hm
    apply (hc.resolve_left (by decide))
    apply scalar_of_cm0
    · exact h0
    · linear_combination (hm-h1)/2
  · have h0 := hh 0 0
    have h1 := hh 1 0
    have hm := hh (-1) 0
    simp [vv,vu,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1 hm
    apply (hc.resolve_left (by decide))
    apply scalar_of_cm0
    · linear_combination h0 - (h1+hm)/2
    · linear_combination (hm-h1)/2
  · have h0 := hh 0 0
    have h1 := hh 0 1
    simp [vv,vu,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    have hz : cm0 c 1 0 = 0 := by linear_combination h1 - h0
    rw [← h0,hz] at hd
    norm_num at hd

lemma null_outer (s : Bool) : qMat iP (powQ s nullQ) = vecMulVec (vu s aa bb) (vv s aa bb) := by
  cases s
  · simp only [powQ,Bool.false_eq_true,if_false,null_mat]
    apply Matrix.ext
    intro j k
    fin_cases j <;> fin_cases k <;> simp [vu,vv,vecMulVec]
  · simp only [powQ,if_true,qMat_star,null_mat]
    apply Matrix.ext
    intro j k
    fin_cases j <;> fin_cases k <;> simp [vu,vv,vecMulVec,mul_comm]

lemma word_outer (l : Letters) (c a : S3) (s : Bool) (h : reduced ((a,s)::l)) :
    ∃ v : Fin 2 → CP, v ≠ 0 ∧
      qMat iP (wordR eP ((a,s)::l) c nullQ) = vecMulVec (cm a *ᵥ vu s aa bb) v := by
  induction l generalizing a s with
  | nil =>
    refine ⟨vv s aa bb ᵥ* cm c, ?_, ?_⟩
    · intro hh
      have he := congrArg (fun v => v ᵥ* cm c⁻¹) hh
      rw [vecMul_vecMul,cm_inv,vecMul_one,zero_vecMul] at he
      cases s
      · have hh := congrFun he 0
        simp [vv] at hh
      · have hh := congrFun he 1
        simp [vv] at hh
    · simp only [wordR,qMat_mul _ iP_sq,null_outer,mul_vecMulVec,vecMulVec_mul,cm]
  | cons x l ih =>
    rcases x with ⟨b,t⟩
    change (s = t ∨ b.val ≠ (b.val.re : Q)) ∧ reduced ((b,t)::l) at h
    obtain ⟨v,hv,he⟩ := ih b t h.2
    refine ⟨edge s t b • v, ?_, ?_⟩
    · intro hz
      exact hv ((smul_eq_zero.mp hz).resolve_left (edge_ne s t b h.1))
    · change qMat iP (qmap eP a.val * powQ s nullQ * wordR eP ((b,t)::l) c nullQ) = _
      rw [qMat_mul _ iP_sq, qMat_mul _ iP_sq, he, null_outer, mul_assoc,
        vecMulVec_mul_vecMulVec,mul_vecMulVec]
      rfl

lemma word_lead_ne (l : Letters) (c : S3) (h : reduced l) : wordR eP l c nullQ ≠ 0 := by
  cases l with
  | nil =>
    intro hz
    have he := congrArg normSq hz
    change normSq (qmap eP c.val) = normSq (0 : Quaternion CP) at he
    rw [← qmap_norm,c.property,map_one,map_zero] at he
    exact one_ne_zero he
  | cons x l =>
    rcases x with ⟨a,s⟩
    obtain ⟨v,hv,he⟩ := word_outer l c a s h
    have hu : cm a *ᵥ vu s aa bb ≠ 0 := by
      intro hh
      have hh' := congrArg (fun v => cm a⁻¹ *ᵥ v) hh
      have hi : cm a⁻¹ * cm a = 1 := by simpa using cm_inv a⁻¹
      rw [mulVec_mulVec,hi,one_mulVec,mulVec_zero] at hh'
      cases s
      · have hh0 := congrFun hh' 0
        simp [vu] at hh0
      · have hh0 := congrFun hh' 1
        simp [vu] at hh0
    have i : ∃ i, (cm a *ᵥ vu s aa bb) i ≠ 0 := by by_contra! h; exact hu (funext h)
    have j : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    intro hz
    rw [hz] at he
    have he' := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m i j) he
    have h0 : qMat iP (0 : Quaternion CP) = 0 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [qMat]
    rw [h0] at he'
    exact (mul_ne_zero hi hj) (by simpa [vecMulVec] using he'.symm)

noncomputable def bm : Matrix (Fin 2) (Fin 2) CP := qMat iP (badQ (eP kap) nullQ)
noncomputable def dd : CP := -2*(1+iP)
noncomputable def dd0 : ℂ := -2*(1+Complex.I)

lemma bm00 : bm 0 0 = dd * (aa*bb)^2 := by
  have h0 : nullQ.re + iP*nullQ.imI = 1 := by
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 0 0) null_mat
    simpa [qMat] using h
  have h1 : nullQ.re - iP*nullQ.imI = aa*bb := by
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 1 1) null_mat
    simpa [qMat] using h
  have hs : nullQ.re^2 + nullQ.imI^2 = aa*bb := by
    calc
      _ = (nullQ.re+iP*nullQ.imI)*(nullQ.re-iP*nullQ.imI) := by
        linear_combination nullQ.imI^2*iP_sq
      _ = _ := by rw [h0,h1,one_mul]
  simp [bm,qMat,badQ,null_norm,hs,dd]
  ring

lemma bm10 : bm 1 0 = eP kap * aa^4 * bb^3 := by
  let u := nullQ
  have h1 : u.re - iP*u.imI = aa*bb := by
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 1 1) null_mat
    simpa [qMat,u] using h
  have h2 : -u.imJ + iP*u.imK = aa := by
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 1 0) null_mat
    simpa [qMat,u] using h
  let a := u.re^3 - 3*u.re*u.imI^2
  let b := 3*u.re^2*u.imI - u.imI^3
  have h3 : (u.re-iP*u.imI)^3 = a-iP*b := by
    dsimp [a,b]
    linear_combination (3*u.re*u.imI^2 - iP*u.imI^3)*iP_sq
  calc
    bm 1 0 = eP kap * (a-iP*b)*(-u.imJ+iP*u.imK) := by
      change -(eP kap*(a*u.imJ-b*u.imK)) + iP*(eP kap*(a*u.imK+b*u.imJ)) = _
      linear_combination (eP kap*b*u.imK)*iP_sq
    _ = _ := by rw [← h3,h1,h2]; ring

lemma dd0_ne : dd0 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [dd0,Complex.mul_re] at h'

lemma bad_lead_ne : badQ (eP kap) nullQ ≠ 0 := by
  intro h
  have hh := bm00
  change qMat iP (badQ (eP kap) nullQ) 0 0 = _ at hh
  have hz : qMat iP (0 : Quaternion CP) 0 0 = 0 := by simp [qMat]
  rw [h,hz] at hh
  have h' := congrArg (eval ![(1 : ℂ),1]) hh
  have h0 : (0 : ℂ) = dd0 := by simpa [dd,dd0,iP,aa,bb] using h'
  exact dd0_ne h0.symm

lemma cm_eval (c : S3) (a b : ℂ) (j k : Fin 2) :
    eval ![a,b] (cm c j k) = cm0 c j k := by
  fin_cases j <;> fin_cases k <;> simp [cm,cm0,qMat,eP,iP]

lemma col_eval (c : S3) (s : Bool) (a b : ℂ) (j : Fin 2) :
    eval ![a,b] ((cm c *ᵥ vu s aa bb) j) = (cm0 c *ᵥ vu s a b) j := by
  cases s <;> simp [vu,Matrix.mulVec,dotProduct,Fin.sum_univ_two,cm_eval,aa,bb]

lemma bm_not_outer (c : S3) (s : Bool) (v : Fin 2 → CP) :
    bm ≠ vecMulVec (cm c *ᵥ vu s aa bb) v := by
  intro h
  have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 0 0) h
  have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) CP => m 1 0) h
  simp only [bm00,bm10,vecMulVec_apply] at h0 h1
  have hw : (cm c *ᵥ vu s aa bb) 1 * (dd * (aa*bb)^2) =
      (cm c *ᵥ vu s aa bb) 0 * (eP kap * aa^4 * bb^3) := by
    rw [h0,h1]
    ring
  have hh (a b : ℂ) : (cm0 c *ᵥ vu s a b) 1 * (dd0*(a*b)^2) =
      (cm0 c *ᵥ vu s a b) 0 * ((kap : ℂ)*a^4*b^3) := by
    have he := congrArg (eval ![a,b]) hw
    simp only [map_mul,map_pow,col_eval] at he
    simpa [dd,dd0,iP,aa,bb,eP] using he
  let w := cm0 c *ᵥ vu s (1 : ℂ) 1
  have hh1 : w 1 * dd0 = w 0 * (kap : ℂ) := by simpa [w] using hh 1 1
  have hp : w 0 * (kap : ℂ) = 0 := by
    cases s
    · have hh2 := hh 1 2
      change w 1 * (dd0*(1*2)^2) = w 0 * ((kap : ℂ)*1^4*2^3) at hh2
      norm_num at hh2
      linear_combination (4*hh1-hh2)/4
    · have hh2 := hh 2 1
      change w 1 * (dd0*(2*1)^2) = w 0 * ((kap : ℂ)*2^4*1^3) at hh2
      norm_num at hh2
      linear_combination (4*hh1-hh2)/12
  have hkap : (kap : ℂ) ≠ 0 := by exact_mod_cast kap_ne
  have hw0 : w 0 = 0 := (mul_eq_zero.mp hp).resolve_right hkap
  have hw1 : w 1 = 0 := by
    rw [hp] at hh1
    exact (mul_eq_zero.mp hh1).resolve_right dd0_ne
  have hd := cm0_det c
  have hc : (0 : ℂ) = 1 := by
    cases s <;> simp [w,vu] at hw0 hw1
    all_goals linear_combination hd - cm0 c 1 1 * hw0 + cm0 c 0 1 * hw1
  norm_num at hc

lemma bad_not_W : bad ∉ W := by
  intro h
  obtain ⟨l,c,hr,he⟩ := W_reduced bad h
  have he' (x : S3) : badQ kap x.val = wordR (RingHom.id ℝ) l c x.val := by
    exact (congrArg Subtype.val (he x)).trans (word_val l c x)
  obtain ⟨k,hk⟩ := even_iff_exists_two_mul.mp (word_even l c he')
  have hh := word_hom l c k hk he' eP nullQ
  rw [null_norm] at hh
  have hk2 : k = 2 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ha : 2-k ≠ 0 := by omega
      have hb : k-2 = 0 := by omega
      rw [zero_pow ha,hb,pow_zero,zero_smul,one_smul] at hh
      exact bad_lead_ne hh.symm
    · have ha : 2-k = 0 := by omega
      have hb : k-2 ≠ 0 := by omega
      rw [ha,pow_zero,zero_pow hb,one_smul,zero_smul] at hh
      exact word_lead_ne l c hr hh
  subst k
  have heq : wordR eP l c nullQ = badQ (eP kap) nullQ := by simpa using hh
  cases l with
  | nil => simp at hk
  | cons x l =>
    rcases x with ⟨a,s⟩
    obtain ⟨v,_,hv⟩ := word_outer l c a s hr
    rw [heq] at hv
    exact bm_not_outer a s v hv

end OMA.S_mo_84877

open OMA.S_mo_84877

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84877.main) := by
  intro h
  exact bad_not_W (F_W bad (h bad bad_poly))
