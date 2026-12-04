import OMAStatements.S_mo_475363

namespace Present4
open OMA.S_mo_475363
variable (K : Type*) [Field K]

lemma list3 {T : Type*} (l : List T) (hl : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
        subst l
        exact ⟨a,b,c,rfl⟩

lemma pair_mem (a b : Arrow4) : arrowElement K a * arrowElement K b ∈ arrowPower K 2 :=
  TwoSidedIdeal.subset_span ⟨[a,b], rfl, by simp⟩

lemma admissible : relationIdeal K ≤ arrowPower K 2 := by
  apply sup_le
  · apply TwoSidedIdeal.span_le.mpr
    rintro x ⟨l, hl, rfl⟩
    obtain ⟨a,b,c,rfl⟩ := list3 l hl
    simpa [mul_assoc] using (arrowPower K 2).mul_mem_right _ _ (pair_mem K a b)
  · apply TwoSidedIdeal.span_le.mpr
    rintro x (⟨a,b,_,_,rfl⟩ | ⟨a,b,c,d,_,_,_,_,rfl⟩)
    · exact pair_mem K a b
    · exact (arrowPower K 2).sub_mem (pair_mem K a b) (pair_mem K c d)

abbrev C := RingQuot (fun x y : PathAlgebra4 K => x - y ∈ relationIdeal K)
noncomputable def q : PathAlgebra4 K →ₐ[K] C K := RingQuot.mkAlgHom K _
noncomputable def v (i : Fin 8) : C K := q K (RingQuot.mkAlgHom K _ (vertexGenerator K i))
noncomputable def a (i : Arrow4) : C K := q K (arrowElement K i)

lemma vv (i j : Fin 8) : v K i * v K j = if i = j then v K i else 0 := by
  have h := RingQuot.mkAlgHom_rel K (s := pathRelations K) (Or.inl ⟨i,j,rfl,rfl⟩)
  simp only [map_mul] at h
  unfold v
  rw [←map_mul, h]
  split <;> simp_all

lemma va (i : Arrow4) : v K i.1 * a K i * v K i.2.1 = a K i := by
  have h := RingQuot.mkAlgHom_rel K (s := pathRelations K) (Or.inr (Or.inr ⟨i,rfl,rfl⟩))
  unfold v a arrowElement
  simp only [map_mul] at h
  rw [←map_mul, ←map_mul, h]

lemma vsum : (∑ i, v K i) = 1 := by
  have h := RingQuot.mkAlgHom_rel K (s := pathRelations K) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  simpa [v] using congrArg (q K) h

lemma q_rel {x y : PathAlgebra4 K} (h : x - y ∈ relationIdeal K) : q K x = q K y :=
  RingQuot.mkAlgHom_rel K (s := fun x y : PathAlgebra4 K => x - y ∈ relationIdeal K) h

lemma vanish {x : PathAlgebra4 K} (hx : x ∈ relationIdeal K) : q K x = 0 := by
  simpa using q_rel K (x := x) (y := 0) (by simpa using hx)

lemma aaa (i j k : Arrow4) : a K i * a K j * a K k = 0 := by
  simp only [a, ← map_mul]
  apply vanish
  apply (show arrowPower K 3 ≤ relationIdeal K from le_sup_left)
  exact TwoSidedIdeal.subset_span ⟨[i,j,k], rfl, by simp [mul_assoc]⟩

lemma aa_bad (i j : Arrow4) (h : i.2.1 = j.1) (ht : j.2.1 ≠ twist i.1) : a K i * a K j = 0 := by
  simp only [a, ← map_mul]
  apply vanish
  unfold relationIdeal
  apply le_sup_right (a := arrowPower K 3)
  exact TwoSidedIdeal.subset_span (Or.inl ⟨i,j,h,ht,rfl⟩)

lemma aa_eq (i j k l : Arrow4) (hi : i.1 = 2 ∨ i.1 = 5) (hk : k.1 = i.1)
    (hij : isBacktrack i j) (hkl : isBacktrack k l) : a K i * a K j = a K k * a K l := by
  simp only [a, ← map_mul]
  apply q_rel
  unfold relationIdeal
  apply le_sup_right (a := arrowPower K 3)
  exact TwoSidedIdeal.subset_span (Or.inr ⟨i,j,k,l,hi,hk,hij,hkl,rfl⟩)

abbrev B := Fin 8 ⊕ (Fin 10 ⊕ Fin 6)
abbrev V (i : Fin 8) : B := .inl i
abbrev A (i : Fin 10) : B := .inr (.inl i)
abbrev S (i : Fin 6) : B := .inr (.inr i)
def sa (i : Fin 10) : Fin 8 := ![1,2,2,4,2,5,3,5,5,6] i
def ta (i : Fin 10) : Fin 8 := ![2,1,4,2,5,2,5,3,6,5] i
def ss (i : Fin 6) : Fin 8 := Fin.castLE (by decide) i + 1
def sl (i : Fin 6) : Fin 10 := ![0,1,6,3,5,9] i
def sr (i : Fin 6) : Fin 10 := ![2,0,8,1,4,7] i
def si (i : Fin 8) : Fin 6 := Fin.ofNat _ (i.val - 1)
def src : B → Fin 8
  | .inl i => i
  | .inr (.inl i) => sa i
  | .inr (.inr i) => ss i
def tgt : B → Fin 8
  | .inl i => i
  | .inr (.inl i) => ta i
  | .inr (.inr i) => twist (ss i)
def ar (i : Fin 10) : Arrow4 := ⟨sa i, ta i, ⟨by fin_cases i <;> simp [edge, sa, ta]⟩⟩
lemma ar_surj : Function.Surjective ar := by
  rintro ⟨i,j,⟨h⟩⟩
  fin_cases i <;> fin_cases j <;> simp [edge] at h
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩ | exact ⟨8,rfl⟩ | exact ⟨9,rfl⟩

def core : B → B → Option B
  | .inl _, j => some j
  | i, .inl _ => some i
  | .inr (.inl p), .inr (.inl r) => if ta r = twist (sa p) then some (S (si (sa p))) else none
  | _, _ => none
def bm (i j : B) : Option B := if tgt i = src j then core i j else none
def om (i j : Option B) : Option B := i.bind fun x => j.bind fun y => bm x y

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma bm_assoc : ∀ i j k : B, om (bm i j) (some k) = om (some i) (bm j k) := by decide
lemma om_assoc (i j k : Option B) : om (om i j) k = om i (om j k) := by
  cases i <;> cases j <;> cases k
  all_goals first | rfl | exact bm_assoc _ _ _ | simp [om]

lemma bm_L (i : Fin 8) (j : B) : bm (V i) j = if i = src j then some j else none := by
  rcases j with j | (j | j) <;> rfl
lemma bm_arr (i j : Fin 10) : bm (A i) (A j) =
    if ta i = sa j ∧ ta j = twist (sa i) then some (S (si (sa i))) else none := by
  simp only [bm, core, src, tgt, ite_and]
  rfl
lemma pair_basis : ∀ i : Fin 6, bm (A (sl i)) (A (sr i)) = some (S i) := by decide
lemma triple_cert : ∀ i j k : Fin 10, om (bm (A i) (A j)) (some (A k)) = none := by decide

set_option maxHeartbeats 1000000 in
lemma pair_cases : ∀ i j : Fin 10, ta i = sa j → ta j = twist (sa i) →
    let u := si (sa i)
    (i = sl u ∧ j = sr u) ∨
    (sa i = 2 ∨ sa i = 5) ∧ sa (sl u) = sa i ∧ ta (sl u) = sa (sr u) ∧
      ta (sr u) = sa (sl u) ∧ ta j = sa i := by decide
lemma sl_src : ∀ i : Fin 6, sa (sl i) = ss i := by decide
lemma sr_tgt : ∀ i : Fin 6, ta (sr i) = twist (ss i) := by decide

noncomputable def e : B → C K
  | .inl i => v K i
  | .inr (.inl i) => a K (ar i)
  | .inr (.inr i) => a K (ar (sl i)) * a K (ar (sr i))
noncomputable def eo (o : Option B) : C K := o.elim 0 (e K)

lemma aL (i : Fin 10) : v K (sa i) * a K (ar i) = a K (ar i) := by
  have h : v K (sa i) * a K (ar i) * v K (ta i) = a K (ar i) := va K (ar i)
  calc
    _ = v K (sa i) * (v K (sa i) * a K (ar i) * v K (ta i)) := by rw [h]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, vv, if_pos rfl, h]

lemma aR (i : Fin 10) : a K (ar i) * v K (ta i) = a K (ar i) := by
  have h : v K (sa i) * a K (ar i) * v K (ta i) = a K (ar i) := va K (ar i)
  calc
    _ = (v K (sa i) * a K (ar i) * v K (ta i)) * v K (ta i) := by rw [h]
    _ = _ := by rw [mul_assoc, vv, if_pos rfl, h]

lemma eL (i : B) : v K (src i) * e K i = e K i := by
  rcases i with i | (i | i)
  · exact (vv K i i).trans (if_pos rfl)
  · exact aL K i
  · simp only [src, e, ← sl_src i, ← mul_assoc, aL]

lemma eR (i : B) : e K i * v K (tgt i) = e K i := by
  rcases i with i | (i | i)
  · exact (vv K i i).trans (if_pos rfl)
  · exact aR K i
  · simp only [tgt, e, ← sr_tgt i, mul_assoc, aR]

lemma mismatch (i j : B) (h : tgt i ≠ src j) : e K i * e K j = 0 := by
  calc
    _ = (e K i * v K (tgt i)) * (v K (src j) * e K j) := by rw [eL, eR]
    _ = _ := by rw [mul_assoc, ← mul_assoc (v K (tgt i)), vv, if_neg h, zero_mul, mul_zero]

lemma emul (i j : B) : e K i * e K j = eo K (bm i j) := by
  by_cases h : tgt i = src j
  · rw [bm, if_pos h]
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · change i = j at h
      subst i
      exact eL K (V j)
    · change i = sa j at h
      subst i
      exact eL K (A j)
    · change i = ss j at h
      subst i
      exact eL K (S j)
    · change ta i = j at h
      subst j
      exact eR K (A i)
    · change a K (ar i) * a K (ar j) = eo K (if ta j = twist (sa i) then some (S (si (sa i))) else none)
      split
      next hj =>
        rcases pair_cases i j h hj with ⟨hi,hj'⟩ | ⟨hi,hk,hm,hn,ho⟩
        · exact congrArg₂ (· * ·) (congrArg (fun n => a K (ar n)) hi) (congrArg (fun n => a K (ar n)) hj')
        · exact aa_eq K _ _ _ _ hi hk ⟨h,ho⟩ ⟨hm,hn⟩
      next hj => exact aa_bad K _ _ h hj
    · simp only [e, eo, core, Option.elim, ← mul_assoc, aaa]
    · change twist (ss i) = j at h
      subst j
      exact eR K (S i)
    · exact aaa K _ _ _
    · simp only [e, eo, core, Option.elim, ← mul_assoc, aaa, zero_mul]
  · rw [bm, if_neg h]
    exact mismatch K i j h

abbrev L := List (ℤ × B)
def oneL : L := [(1,V 0),(1,V 1),(1,V 2),(1,V 3),(1,V 4),(1,V 5),(1,V 6),(1,V 7)]
def negL (l : L) : L := l.map fun (z,i) => (-z,i)
def line (x y : ℤ × B) : L := (bm x.2 y.2).elim [] fun i => [(x.1 * y.1,i)]
def mulL (l m : L) : L := l.flatMap fun x => m.flatMap (line x)
def coeff (l : L) (i : B) : ℤ := (l.map fun (z,j) => if i = j then z else 0).sum

def pL : Fin 3 → L := ![
  [(1,V 1),(1,V 3),(1,V 5),(1,V 7)],
  [(1,V 2),(1,V 3),(1,V 6),(1,V 7),
   (1,A 0),(1,A 1),(1,A 2),(1,A 3),(-1,A 4),(1,A 5),(1,A 6),(1,A 7),(1,A 8),(1,A 9),
   (1,S 0),(-1,S 1),(-1,S 2),(1,S 3),(1,S 4),(-1,S 5)],
  [(1,V 4),(1,V 5),(1,V 6),(1,V 7)]]
def chooseL (bit : Bool) (l : L) := if bit then l else oneL ++ negL l
def cutL (i : Fin 8) : L := mulL (chooseL (i.val.testBit 0) (pL 0)) (chooseL (i.val.testBit 2) (pL 2))
def zL (i : Fin 8) : L := mulL (mulL (cutL i) (pL 1)) (cutL i)
def topL (i : Fin 8) : L :=
  let z := zL i
  if !i.val.testBit 0 && !i.val.testBit 2 then z ++ z ++ negL (mulL z z) else mulL z z
def vertL (i : Fin 8) : L := if i.val.testBit 1 then topL i else cutL i ++ negL (topL i)
def arrL (i : Fin 10) : L :=
  let l := mulL (mulL [(1,V (sa i))] (pL 1)) [(1,V (ta i))]
  if i = 4 then negL l else l

def br (i j : Fin 3) : L := mulL (mulL (pL i) (pL j)) (pL i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cert : (∀ i : Fin 3, ∀ k : B, coeff (mulL (pL i) (pL i)) k = coeff (pL i) k) ∧
    (∀ k : B, coeff (mulL (pL 0) (pL 2)) k = coeff (mulL (pL 2) (pL 0)) k) ∧
    (∀ k : B, coeff (br 0 1) k = coeff (br 1 0) k) ∧
    (∀ k : B, coeff (br 1 2) k = coeff (br 2 1) k) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cert_v : ∀ i : Fin 8, ∀ k : B, coeff (vertL i) k = coeff [(1,V i)] k := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cert_a : ∀ i : Fin 10, ∀ k : B, coeff (arrL i) k = coeff [(1,A i)] k := by decide

section
variable {R : Type*} [Ring R] (f : B → R)
def ev (l : L) : R := (l.map fun (z,i) => z • f i).sum
lemma ev_app (l m : L) : ev f (l ++ m) = ev f l + ev f m := by simp [ev]
lemma ev_neg (l : L) : ev f (negL l) = -ev f l := by
  induction l with
  | nil => simp [ev, negL]
  | cons x l ih =>
    rcases x with ⟨z,i⟩
    simp only [negL, List.map_cons, ev, List.sum_cons, neg_zsmul] at ih ⊢
    rw [ih, neg_add]
lemma ev_flat {T : Type*} (l : List T) (g : T → L) :
    ev f (l.flatMap g) = (l.map fun x => ev f (g x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ev_app, ih]
lemma ev_mul (hm : ∀ i j, f i * f j = (bm i j).elim 0 f) (l m : L) :
    ev f (mulL l m) = ev f l * ev f m := by
  simp only [mulL, ev_flat]
  induction l with
  | nil => simp [ev]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ev] at ih ⊢
    rw [add_mul, ← ih, add_right_cancel_iff]
    clear ih
    rcases x with ⟨z,i⟩
    induction m with
    | nil => simp
    | cons y m ih' =>
      rcases y with ⟨w,j⟩
      simp only [List.map_cons, List.sum_cons] at ih' ⊢
      rw [mul_add, ih']
      congr 1
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hm]
      cases h : bm i j <;> simp [line, h]
lemma ev_coeff (l : L) : ev f l = ∑ i, coeff l i • f i := by
  classical
  induction l with
  | nil => simp [ev, coeff]
  | cons x l ih =>
    rcases x with ⟨z,j⟩
    change z • f j + ev f l = _
    rw [ih]
    simp only [coeff, List.map_cons, List.sum_cons, add_zsmul, Finset.sum_add_distrib]
    congr 1
    simp
lemma ev_eq {l m : L} (h : ∀ k, coeff l k = coeff m k) : ev f l = ev f m := by
  simp only [ev_coeff, h]
lemma ev_single (i : B) : ev f [(1,i)] = f i := by simp [ev]
end

lemma cev_mul (l m : L) : ev (e K) (mulL l m) = ev (e K) l * ev (e K) m :=
  ev_mul (e K) (emul K) l m
lemma cev_one : ev (e K) oneL = 1 := by
  simpa [ev, oneL, e, Fin.sum_univ_succ, add_assoc] using vsum K
noncomputable def p (i : Fin 3) : C K := ev (e K) (pL i)

lemma pres (x y : FreeMonoid (Fin 3)) (h : demRelations x y) :
    FreeMonoid.lift (p K) x = FreeMonoid.lift (p K) y := by
  rcases h with ⟨i,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp only [map_mul, demGen, FreeMonoid.lift_eval_of]
  · simpa only [cev_mul, p] using ev_eq (e K) (cert.1 i)
  · simpa only [cev_mul, p] using ev_eq (e K) cert.2.1
  · simpa only [br, cev_mul, p] using ev_eq (e K) cert.2.2.1
  · simpa only [br, cev_mul, p] using ev_eq (e K) cert.2.2.2

abbrev g : Fin 3 → Demazure4 := PresentedMonoid.of demRelations
noncomputable def toC : Hecke4 K →ₐ[K] C K :=
  MonoidAlgebra.lift K (C K) Demazure4 (PresentedMonoid.lift (p K) (pres K))

set_option maxHeartbeats 3000000 in
lemma gen (R : Subalgebra K (C K)) (hp : ∀ i, p K i ∈ R) :
    (∀ i, v K i ∈ R) ∧ (∀ i, a K (ar i) ∈ R) := by
  have hn {x : C K} (hx : x ∈ R) : -x ∈ R := @Subalgebra.neg_mem K (C K) _ _ _ R x hx
  have hc (b : Bool) (i : Fin 3) : ev (e K) (chooseL b (pL i)) ∈ R := by
    cases b
    · simp only [chooseL, Bool.false_eq_true, if_false, ev_app, ev_neg, cev_one]
      exact R.add_mem R.one_mem (hn (hp i))
    · exact hp i
  have hcut (i : Fin 8) : ev (e K) (cutL i) ∈ R := by
    rw [cutL, cev_mul]
    exact R.mul_mem (hc _ _) (hc _ _)
  have hz (i : Fin 8) : ev (e K) (zL i) ∈ R := by
    simp only [zL, cev_mul]
    exact R.mul_mem (R.mul_mem (hcut i) (hp 1)) (hcut i)
  have ht (i : Fin 8) : ev (e K) (topL i) ∈ R := by
    unfold topL
    split <;> simp only [ev_app, ev_neg, cev_mul]
    · exact R.add_mem (R.add_mem (hz i) (hz i)) (hn (R.mul_mem (hz i) (hz i)))
    · exact R.mul_mem (hz i) (hz i)
  have hv (i : Fin 8) : v K i ∈ R := by
    have he := ev_eq (e K) (cert_v i)
    rw [ev_single] at he
    change ev (e K) (vertL i) = v K i at he
    rw [← he, vertL]
    split
    · exact ht i
    · simp only [ev_app, ev_neg]
      exact R.add_mem (hcut i) (hn (ht i))
  refine ⟨hv, fun i => ?_⟩
  have he := ev_eq (e K) (cert_a i)
  rw [ev_single] at he
  change ev (e K) (arrL i) = a K (ar i) at he
  rw [← he]
  unfold arrL
  have hm : v K (sa i) * p K 1 * v K (ta i) ∈ R := R.mul_mem (R.mul_mem (hv _) (hp _)) (hv _)
  split <;> simp only [ev_neg, cev_mul, ev_single, e]
  · exact hn hm
  · exact hm

set_option maxHeartbeats 3000000 in
lemma toC_surj : Function.Surjective (toC K) := by
  let R := (toC K).range
  have hp (i : Fin 3) : p K i ∈ R := ⟨MonoidAlgebra.of K _ (g i), by
    simp [toC, MonoidAlgebra.of_apply]⟩
  obtain ⟨hv,ha⟩ := gen K R hp
  intro x
  change x ∈ R
  obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective K (fun x y : PathAlgebra4 K => x - y ∈ relationIdeal K) x
  obtain ⟨z,rfl⟩ := RingQuot.mkAlgHom_surjective K (pathRelations K) y
  let f := (q K).comp (RingQuot.mkAlgHom K (pathRelations K))
  change f z ∈ R
  refine FreeAlgebra.induction K PathGenerators ?_ ?_ ?_ ?_ z
  · intro r
    rw [f.commutes]
    exact R.algebraMap_mem r
  · rintro (i | b)
    · exact hv i
    · obtain ⟨i,rfl⟩ := ar_surj b
      exact ha i
  · intro x y hx hy
    rw [map_mul]
    exact R.mul_mem hx hy
  · intro x y hx hy
    rw [map_add]
    exact R.add_mem hx hy

lemma ar_key : ∀ i j : Fin 10, sa i = sa j → ta i = ta j → i = j := by decide
noncomputable def idx (a : Arrow4) : Fin 10 := (ar_surj a).choose
lemma idx_ar (i : Fin 10) : idx (ar i) = i :=
  ar_key _ _ (congrArg (fun a : Arrow4 => a.1) (ar_surj (ar i)).choose_spec)
    (congrArg (fun a : Arrow4 => a.2.1) (ar_surj (ar i)).choose_spec)

abbrev Mat := Matrix B B K
def mat (x : Option B) : Mat K := Matrix.of fun i j => if om x (some j) = some i then 1 else 0
lemma mat_none : mat K none = 0 := by ext i j; simp [mat, om]
lemma mat_mul (x y : Option B) : mat K x * mat K y = mat K (om x y) := by
  ext i j
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, om_assoc]
  cases h : om y (some j) with
  | none => simp [om]
  | some k => simp [mul_ite]
lemma mat_sum : (∑ i : Fin 8, mat K (some (V i))) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, mat, Matrix.of_apply, Matrix.one_apply]
  change (∑ k : Fin 8, (if bm (V k) j = some i then 1 else 0 : K)) = _
  simp only [bm_L]
  rw [Finset.sum_eq_single (src j)]
  · simp [eq_comm]
  · intro k _ h
    simp [h]
  · simp

noncomputable def fm : FreeAlgebra K PathGenerators →ₐ[K] Mat K := FreeAlgebra.lift K
  (Sum.elim (fun i => mat K (some (V i))) (fun a => mat K (some (A (idx a)))))
lemma fm_v (i : Fin 8) : fm K (vertexGenerator K i) = mat K (some (V i)) := by
  simp [fm, vertexGenerator]
lemma fm_a (i : Fin 10) : fm K (arrowGenerator K (ar i)) = mat K (some (A i)) := by
  simp [fm, arrowGenerator, idx_ar]

noncomputable def pm : PathAlgebra4 K →ₐ[K] Mat K := RingQuot.liftAlgHom K ⟨fm K, by
  intro x y h
  rcases h with ⟨i,j,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨b,rfl,rfl⟩
  · simp only [map_mul, fm_v, mat_mul]
    change mat K (bm (V i) (V j)) = _
    by_cases hij : i = j <;> simp [bm_L, src, hij, fm_v, mat_none]
  · simpa only [map_sum, fm_v, map_one] using mat_sum K
  · obtain ⟨i, rfl⟩ := ar_surj b
    simp only [map_mul, fm_v, fm_a, mat_mul]
    change mat K (om (bm (V (sa i)) (A i)) (some (V (ta i)))) = _
    simp [src, om, bm, core, tgt]⟩

lemma pm_a (i : Fin 10) : pm K (arrowElement K (ar i)) = mat K (some (A i)) := by
  simpa only [pm, arrowElement, RingQuot.liftAlgHom_mkAlgHom_apply] using fm_a K i

lemma pm_kills : relationIdeal K ≤ TwoSidedIdeal.ker (pm K).toRingHom := by
  apply sup_le
  · apply TwoSidedIdeal.span_le.mpr
    rintro x ⟨l, hl, rfl⟩
    obtain ⟨b,c,d,rfl⟩ := list3 l hl
    obtain ⟨i,rfl⟩ := ar_surj b
    obtain ⟨j,rfl⟩ := ar_surj c
    obtain ⟨k,rfl⟩ := ar_surj d
    apply (TwoSidedIdeal.mem_ker (pm K).toRingHom).mpr
    change pm K (arrowElement K (ar i) * (arrowElement K (ar j) * (arrowElement K (ar k) * 1))) = 0
    simp only [mul_one, ← mul_assoc, map_mul, pm_a, mat_mul]
    change mat K (om (bm (A i) (A j)) (some (A k))) = 0
    rw [triple_cert, mat_none]
  · apply TwoSidedIdeal.span_le.mpr
    rintro x (⟨b,c,h,ht,rfl⟩ | ⟨b,c,d,f,h,h',hb,hc,rfl⟩)
    · obtain ⟨i,rfl⟩ := ar_surj b
      obtain ⟨j,rfl⟩ := ar_surj c
      apply (TwoSidedIdeal.mem_ker (pm K).toRingHom).mpr
      change pm K (arrowElement K (ar i) * arrowElement K (ar j)) = 0
      simp only [map_mul, pm_a, mat_mul]
      change mat K (bm (A i) (A j)) = 0
      change ta i = sa j at h
      change ta j ≠ twist (sa i) at ht
      simp [bm_arr, h, ht, mat_none]
    · obtain ⟨i,rfl⟩ := ar_surj b
      obtain ⟨j,rfl⟩ := ar_surj c
      obtain ⟨k,rfl⟩ := ar_surj d
      obtain ⟨l,rfl⟩ := ar_surj f
      apply (TwoSidedIdeal.mem_ker (pm K).toRingHom).mpr
      change pm K (_ - _) = 0
      simp only [map_sub, sub_eq_zero, map_mul, pm_a, mat_mul]
      change mat K (bm (A i) (A j)) = mat K (bm (A k) (A l))
      change sa i = 2 ∨ sa i = 5 at h
      change sa k = sa i at h'
      change ta i = sa j ∧ ta j = sa i at hb
      change ta k = sa l ∧ ta l = sa k at hc
      have ht : twist (sa i) = sa i := by rcases h with h | h <;> rw [h] <;> decide
      simp [bm_arr, hb.1, hb.2, hc.1, hc.2, h', ht]

noncomputable def cm : C K →ₐ[K] Mat K := RingQuot.liftAlgHom K ⟨pm K, by
  intro x y h
  exact sub_eq_zero.mp ((map_sub (pm K) x y).symm.trans
    ((TwoSidedIdeal.mem_ker _).mp (pm_kills K h)))⟩

lemma cm_e (i : B) : cm K (e K i) = mat K (some i) := by
  rcases i with i | (i | i)
  · change cm K (q K (RingQuot.mkAlgHom K _ (vertexGenerator K i))) = _
    simpa only [cm, q, pm, RingQuot.liftAlgHom_mkAlgHom_apply] using fm_v K i
  · change cm K (q K (arrowElement K (ar i))) = _
    simpa only [cm, q, RingQuot.liftAlgHom_mkAlgHom_apply] using pm_a K i
  · simp only [e, a, map_mul, cm, q, RingQuot.liftAlgHom_mkAlgHom_apply, pm_a, mat_mul]
    exact congrArg (mat K) (pair_basis i)

noncomputable def coords : C K →ₗ[K] (B → K) where
  toFun x i := cm K x i (V (tgt i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
lemma detect : ∀ i j : B, bm i (V (tgt j)) = some j ↔ i = j := by decide
lemma coords_e (i : B) : coords K (e K i) = Pi.single i 1 := by
  ext j
  change cm K (e K i) j (V (tgt j)) = _
  rw [cm_e]
  change (if bm i (V (tgt j)) = some j then 1 else 0) = _
  by_cases h : i = j
  · rw [if_pos ((detect i j).mpr h)]
    subst j
    simp
  · rw [if_neg (fun hh => h ((detect i j).mp hh))]
    simp [Ne.symm h]
lemma coords_surj : Function.Surjective (coords K) := by
  classical
  intro f
  refine ⟨∑ i : B, f i • e K i, ?_⟩
  ext i
  simp only [map_sum, map_smul, coords_e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

@[local simp] lemma gg (i : Fin 3) : g i * g i = g i := by
  simpa only [g, PresentedMonoid.of, map_mul] using
    (PresentedMonoid.mk_eq_mk_of_rel (rels := demRelations) (Or.inl ⟨i,rfl,rfl⟩))
lemma gac : g 0 * g 2 = g 2 * g 0 := by
  simpa only [g, PresentedMonoid.of, map_mul] using
    (PresentedMonoid.mk_eq_mk_of_rel (rels := demRelations) (Or.inr (Or.inl ⟨rfl,rfl⟩)))
lemma gaba : g 0 * g 1 * g 0 = g 1 * g 0 * g 1 := by
  simpa only [g, PresentedMonoid.of, map_mul] using
    (PresentedMonoid.mk_eq_mk_of_rel (rels := demRelations) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
lemma gbcb : g 1 * g 2 * g 1 = g 2 * g 1 * g 2 := by
  simpa only [g, PresentedMonoid.of, map_mul] using
    (PresentedMonoid.mk_eq_mk_of_rel (rels := demRelations) (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))

abbrev f1 : Fin 2 → Demazure4 := ![1, g 0]
abbrev f2 : Fin 3 → Demazure4 := ![1, g 1, g 0 * g 1]
abbrev f3 : Fin 4 → Demazure4 := ![1, g 2, g 1 * g 2, g 0 * (g 1 * g 2)]
abbrev step : Fin 3 → Demazure4 := ![1, g 0, g 1]
lemma n3 (i : Fin 3) (u : Fin 4) : ∃ v : Fin 4, ∃ j : Fin 3, g i * f3 u = f3 v * step j := by
  have h (x : Demazure4) : g 1 * (g 0 * (g 1 * x)) = g 0 * (g 1 * (g 0 * x)) := by
    simpa only [mul_assoc] using congrArg (· * x) gaba.symm
  fin_cases i <;> fin_cases u
  · exact ⟨0,1,by simp⟩
  · exact ⟨1,1,gac⟩
  · exact ⟨3,0,by simp⟩
  · exact ⟨3,0,by simp [← mul_assoc]⟩
  · exact ⟨0,2,by simp⟩
  · exact ⟨2,0,by simp⟩
  · exact ⟨2,0,by simp [← mul_assoc]⟩
  · refine ⟨3,1,?_⟩
    change g 1 * (g 0 * (g 1 * g 2)) = (g 0 * (g 1 * g 2)) * g 0
    rw [h, mul_assoc, mul_assoc, ← gac]
  · exact ⟨1,0,rfl⟩
  · exact ⟨1,0,by simp⟩
  · refine ⟨2,2,?_⟩
    change g 2 * (g 1 * g 2) = (g 1 * g 2) * g 1
    simpa only [mul_assoc] using gbcb.symm
  · refine ⟨3,2,?_⟩
    change g 2 * (g 0 * (g 1 * g 2)) = (g 0 * (g 1 * g 2)) * g 1
    rw [← mul_assoc, ← gac, mul_assoc, mul_assoc, ← mul_assoc (g 2), ← gbcb]
lemma n2 (i u : Fin 3) : ∃ v : Fin 3, ∃ j : Fin 2, step i * f2 u = f2 v * f1 j := by
  fin_cases i <;> fin_cases u
  · exact ⟨0,0,rfl⟩
  · exact ⟨1,0,by simp⟩
  · exact ⟨2,0,by simp⟩
  · exact ⟨0,1,by simp⟩
  · exact ⟨2,0,by simp⟩
  · exact ⟨2,0,by simp [← mul_assoc]⟩
  · exact ⟨1,0,rfl⟩
  · exact ⟨1,0,by simp⟩
  · refine ⟨2,1,?_⟩
    change g 1 * (g 0 * g 1) = (g 0 * g 1) * g 0
    simpa only [mul_assoc] using gaba.symm
lemma n1 (i j : Fin 2) : ∃ k : Fin 2, f1 i * f1 j = f1 k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨1,by simp⟩
def words (i : Fin 4 × Fin 3 × Fin 2) : Demazure4 := f3 i.1 * (f2 i.2.1 * f1 i.2.2)
lemma words_surj : Function.Surjective words := by
  intro x
  induction x using PresentedMonoid.inductionOn with
  | h w =>
    induction w using FreeMonoid.inductionOn' with
    | one => exact ⟨(0,0,0), by simp [words]⟩
    | of_mul i w ih =>
      obtain ⟨⟨u,v,w'⟩, hw⟩ := ih
      obtain ⟨u',j, hu⟩ := n3 i u
      obtain ⟨v',k, hv⟩ := n2 j v
      obtain ⟨w'', hk⟩ := n1 k w'
      refine ⟨(u',v',w''), ?_⟩
      rw [map_mul, ← hw]
      change f3 u' * (f2 v' * f1 w'') = g i * (f3 u * (f2 v * f1 w'))
      rw [← mul_assoc (g i), hu, mul_assoc, ← mul_assoc (step j), hv, mul_assoc, hk]
lemma hecke_span : Submodule.span K (Set.range ((MonoidAlgebra.of K Demazure4) ∘ words)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨i,rfl⟩ := words_surj m
    exact Submodule.subset_span ⟨i,rfl⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | smul c x hx => exact Submodule.smul_mem _ c hx
lemma hecke_fd : Module.Finite K (Hecke4 K) := by
  classical
  refine Module.Finite.of_fg_top ⟨Finset.univ.image ((MonoidAlgebra.of K Demazure4) ∘ words), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact hecke_span K
lemma hecke_dim : Module.finrank K (Hecke4 K) ≤ 24 := by
  simpa using finrank_le_of_span_eq_top (hecke_span K)

end Present4

open Present4 OMA.S_mo_475363

theorem OMA.solution : type_of% @OMA.S_mo_475363.main := by
  intro K inst
  refine ⟨⟨3, by omega, le_sup_left⟩, admissible K, ?_⟩
  have : Module.Finite K (Hecke4 K) := hecke_fd K
  have : Module.Finite K (C K) := Module.Finite.of_surjective (toC K).toLinearMap (toC_surj K)
  have hlo : 24 ≤ Module.finrank K (C K) := by
    simpa [B] using LinearMap.finrank_le_finrank_of_surjective (coords_surj K)
  have hle : Module.finrank K (C K) ≤ Module.finrank K (Hecke4 K) :=
    LinearMap.finrank_le_finrank_of_surjective (f := (toC K).toLinearMap) (toC_surj K)
  have heq : Module.finrank K (Hecke4 K) = Module.finrank K (C K) := by
    have := hecke_dim K
    omega
  have H := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
    (V := Hecke4 K) (V₂ := C K) heq (f := (toC K).toLinearMap)
  have hi : Function.Injective (toC K).toLinearMap := H.mpr (toC_surj K)
  exact ⟨(AlgEquiv.ofBijective (toC K) ⟨hi, toC_surj K⟩).symm⟩
