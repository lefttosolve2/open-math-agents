import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Checked row placements for boards of side fifty.
Credit: @Katsurado
-/

namespace Side50NativeLeaf4
namespace ToroidalSide50
open Finset
abbrev K := Fin 50

def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- A placement theorem for the largest requested number of pairs at a fixed triple count. -/
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)

/-- Unused row labels can carry artificial pairs. Restriction afterwards preserves all original rows. -/
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 50)
    (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card ≤ p) (tc : T.card=t)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
  classical
  have subset : P⊆Tᶜ := fun _ hi=> mem_compl.mpr (disjoint_left.mp dis hi)
  have room : p ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
  let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
  have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
  have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
    intro i hi
    by_cases inside:i∈P
    · rw [same i (mem_union_left _ inside)]
      exact two i inside
    · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
      rw [show RR i=({0,1}:Finset K) from if_neg outside]
      decide) (fun i hi=> by rw [same i (mem_union_right _ hi)]; exact three i hi)
  have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
    (fun hp=> mem_union_left _ (sub hp)) (mem_union_right _)
  refine ⟨h,fun i hi j hj ne=>?_⟩
  simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne

def SmallRows : Prop :=
  ∀(R : K→Finset K) (xs ys : List K), (xs++ys).Nodup → xs.length ≤ 2 →
    ys.length+2*xs.length ≤ 17 → (∀i∈xs,(R i).card=3) → (∀i∈ys,(R i).card=2) →
    Placed R (xs++ys).toFinset

theorem of_max_cases (small : SmallRows)
    (large : ∀t,3 ≤ t→t ≤ 7→ExactRows t (17-2*t))
    (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (perm : r.Perm (s.toList.map (fun i=>(R i).card))) (entries : ∀k∈r,k=2 ∨ k=3)
    (bound : r.count 3 ≤ 7) (ceiling : r.count 2+2*r.count 3 ≤ 17) : Placed R s := by
  classical
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=> f i==3)
  let ys := s.toList.filter (fun i=>!(f i==3))
  have split : (xs++ys).Perm s.toList := List.filter_append_perm _ _
  have nd := split.nodup_iff.mpr s.nodup_toList
  have tx (i) (hi:i∈xs) : f i=3 := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have py (i) (hi:i∈ys) : f i=2 := by
    have h:=List.mem_filter.mp hi
    have occ : f i∈r := perm.mem_iff.mpr (List.mem_map_of_mem (f:=f) h.1)
    rcases entries _ occ with e|e
    · exact e
    · simp [e] at h
  have mx : xs.map f=List.replicate xs.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
  have both : r.Perm ((xs++ys).map f) := perm.trans (split.map f).symm
  rw [List.map_append,mx,my] at both
  have cx : r.count 3=xs.length := by simpa [List.count_replicate] using both.count_eq 3
  have cy : r.count 2=ys.length := by simpa [List.count_replicate] using both.count_eq 2
  have budget : ys.length+2*xs.length ≤ 17 := by omega
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  by_cases low : xs.length ≤ 2
  · exact small R xs ys nd low budget tx py
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]
  exact fewer_pairs (large xs.length (by omega) (by omega)) (by omega) R _ _ dis (by omega) tc
    (fun i hi=> py i (List.mem_toFinset.mp hi)) (fun i hi=> tx i (List.mem_toFinset.mp hi))

end ToroidalSide50

namespace ToroidalPrimePowerCoeff
open Polynomial
open scoped BigOperators

/-- Evaluation at a primitive prime-power root cannot kill an integer polynomial
whose value at 1 is nonzero modulo the underlying prime. -/
theorem survives {p : ℕ} [Fact p.Prime] (a : ℕ) {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ (p^(a+1))) (f : ℤ[X]) (unit : ¬(p:ℤ) ∣ f.eval 1) :
    aeval ζ f ≠ 0 := by
  intro zero
  have pp : 0 < p^(a+1) := pow_pos (Fact.out : p.Prime).pos _
  have integral : IsIntegral ℤ ζ := ⟨cyclotomic (p^(a+1)) ℤ,cyclotomic.monic _ _,
    by rw [cyclotomic_eq_minpoly prim pp];exact minpoly.aeval _ _⟩
  have divides : cyclotomic (p^(a+1)) ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly prim pp]
    exact (minpoly.isIntegrallyClosed_dvd_iff integral f).1 zero
  obtain ⟨g, hg⟩ := divides
  apply unit
  refine ⟨g.eval 1,?_⟩
  rw [hg,eval_mul,eval_one_cyclotomic_prime_pow]

structure Link (ι : Type*) where
  src : ι
  dst : ι
  gap : ℕ

/-- One factor for every forbidden difference. Duplicated factors allow padding. -/
noncomputable def factors {ι : Type*} {A : Type*} [CommRing A] (u : A) :
    List (Link ι) → MvPolynomial ι A
  | [] => 1
  | e :: es => (MvPolynomial.X e.dst + MvPolynomial.C (-(u^e.gap))*MvPolynomial.X e.src) *
      factors u es

theorem factors_map {ι A B : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    (u : A) (es : List (Link ι)) : MvPolynomial.map h (factors u es)=factors (h u) es := by
  induction es with
  | nil => simp [factors]
  | cons e es ih => simp [factors,ih]

theorem factors_degree {ι A : Type*} [CommRing A] [Nontrivial A] (u:A) (es:List (Link ι)) :
    (factors u es).totalDegree ≤ es.length := by
  induction es with
  | nil => simp [factors]
  | cons e es ih =>
    have mul := MvPolynomial.totalDegree_mul (MvPolynomial.C (-(u^e.gap)))
      (MvPolynomial.X e.src : MvPolynomial ι A)
    have dg : (MvPolynomial.X e.dst + MvPolynomial.C (-(u^e.gap))*MvPolynomial.X e.src :
        MvPolynomial ι A).totalDegree ≤ 1 := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      exact max_le (by simp) (by simpa only [MvPolynomial.totalDegree_C,
        MvPolynomial.totalDegree_X,Nat.zero_add] using mul)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add dg ih)

/-- The polynomial avoiding the specified differences is nonzero somewhere on
any offset lists of the required sizes. Its central coefficient is read in ℤ,
with the shift exponents suppressed. -/
theorem offsets {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] (a : ℕ)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ (p^(a+1))) (es : List (Link ι))
    (t : ι →₀ ℕ) (full : es.length=t.degree)
    (unit : ¬ (p:ℤ) ∣ (factors (1:ℤ) es).coeff t)
    (L : ι → Finset (Fin (p^(a+1)))) (room : ∀i,t i<(L i).card) :
    ∃ x : ι → Fin (p^(a+1)), (∀i,x i∈L i) ∧
      ∀ e∈es, ζ^(x e.dst).val ≠ ζ^e.gap*ζ^(x e.src).val := by
  classical
  let f : ℤ[X] := (factors (Polynomial.X : ℤ[X]) es).coeff t
  have spec {A : Type} [CommRing A] (g : ℤ[X] →+* A) :
      g f=(factors (g Polynomial.X) es).coeff t := by
    rw [←factors_map g Polynomial.X es,MvPolynomial.coeff_map]
  have e1 : f.eval 1=(factors (1:ℤ) es).coeff t := by
    simpa using spec (evalRingHom (1:ℤ))
  have u : ¬(p:ℤ) ∣ f.eval 1 := by rwa [e1]
  have c : (factors ζ es).coeff t ≠ 0 := by
    have eq : aeval ζ f=(factors ζ es).coeff t := by
      simpa using spec (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    rw [←eq]
    exact survives a prim f u
  have deg : (factors ζ es).totalDegree=t.degree := by
    refine le_antisymm ((factors_degree ζ es).trans full.le) ?_
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr c)
  let letter : Fin (p^(a+1)) ↪ ℂ := ⟨fun i=>ζ^i.val,fun i j h=> Fin.ext (prim.pow_inj i.isLt j.isLt h)⟩
  obtain ⟨v,hv,nonzero⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
    (factors ζ es) t c deg (fun i=>(L i).map letter) (by simpa using room)
  choose x hx heq using fun i=> Finset.mem_map.mp (hv i)
  refine ⟨x,hx,?_⟩
  have avoid (ls : List (Link ι)) (nz : MvPolynomial.eval v (factors ζ ls)≠0) :
      ∀ e∈ls,v e.dst ≠ ζ^e.gap*v e.src := by
    induction ls with
    | nil => simp
    | cons k ls ih =>
      have both : (v k.dst+(-(ζ^k.gap))*v k.src) * MvPolynomial.eval v (factors ζ ls)≠0 := by
        simpa [factors] using nz
      intro e he
      rcases List.mem_cons.mp he with rfl | rest
      · intro bad
        apply both
        rw [bad,neg_mul,add_neg_cancel,zero_mul]
      · exact ih (right_ne_zero_of_mul both) e rest
  intro e he
  have h:=avoid es nonzero e he
  rw [←heq e.dst,←heq e.src] at h
  exact h

end ToroidalPrimePowerCoeff

namespace ToroidalPrimePowerCoeff
open Polynomial

private theorem root_add {N:ℕ} [NeZero N] {ζ:ℂ} (prim:IsPrimitiveRoot ζ N)
    (x y:Fin N) : ζ^(x+y).val=ζ^x.val*ζ^y.val := by
  let q:=x.val+y.val
  have h : ζ^(q%N)=ζ^q := by
    calc
      ζ^(q%N) = ζ^(q%N)*(ζ^N)^(q/N) := by simp [prim.pow_eq_one]
      _ = ζ^q := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  change ζ^(q%N)=ζ^x.val*ζ^y.val
  exact h.trans (pow_add ζ x.val y.val)

/-- A physical packing criterion on a cyclic group of prime-power order.
The link (i,j,d) means exactly that x_j−x_i must avoid d modulo the side length. -/
theorem row_lists {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    (a:ℕ) [NeZero (p^(a+1))] (A L : ι → Finset (Fin (p^(a+1))))
    (es : List (Link ι)) (t : ι →₀ ℕ) (degree : es.length=t.degree)
    (unit : ¬(p:ℤ) ∣ (factors (1:ℤ) es).coeff t)
    (covers:∀ i j, i < j → ∀ u∈A i, ∀ v∈A j, (⟨i,j,(u-v).val⟩:Link ι)∈es)
    (room:∀i,t i<(L i).card) :
    ∃ x : ι→Fin (p^(a+1)),(∀i,x i∈L i) ∧
      ∀i j,i < j→∀u∈A i,∀v∈A j,u+x i≠v+x j := by
  classical
  have pos : 0 < p^(a+1) := pow_pos (Fact.out:p.Prime).pos _
  obtain ⟨ζ, prim⟩ : ∃ ζ:ℂ, IsPrimitiveRoot ζ (p^(a+1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt pos)⟩
  obtain ⟨x,allowed,avoid⟩ := offsets a prim es t degree unit L room
  refine ⟨x,allowed,?_⟩
  intro i j lt u hu v hv eq
  have offset : x j=(u-v)+x i := by
    calc
      x j = v+x j-v := by abel
      _ = u+x i-v := by rw [eq]
      _ = (u-v)+x i := by abel
  exact avoid ⟨i,j,(u-v).val⟩ (covers _ _ lt _ hu _ hv)
    ((congrArg (fun z : Fin (p^(a+1))=>ζ^z.val) offset).trans (root_add prim _ _))

end ToroidalPrimePowerCoeff

namespace ToroidalPrimePowerCoeff
open Finset MvPolynomial
variable {m N : ℕ} [NeZero N]

def differences (S T : Finset (Fin N)) : Finset (Fin N) := (S×ˢT).image (fun z=> z.1-z.2)
private noncomputable def block (A:Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ) (i j : Fin m) : List (Link (Fin m)) :=
  let D:=differences (A i) (A j)
  (D.toList++List.replicate (w i j-D.card) 0).map fun d : Fin N=>⟨i,j,d.val⟩
private noncomputable def links (A:Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ) :=
  (univ : Finset (Fin m)).toList.flatMap fun i=>(Ioi i).toList.flatMap (fun j=> block A w i j)

private theorem factors_append {ι R : Type*} [CommRing R] (z:R) (s t:List (Link ι)) :
    factors z (s++t)=factors z s*factors z t := by
  induction s with
  | nil => simp [factors]
  | cons e s ih => simp [factors,ih,mul_assoc]

private theorem flat {α ι R : Type*} [CommRing R] (u:R) (s:Finset α) (b:α→List (Link ι)) :
    factors u (s.toList.flatMap b)=∏i∈s,factors u (b i) := by
  have gen (l:List α) : factors u (l.flatMap b)=(l.map (fun i=> factors u (b i))).prod := by
    induction l with
    | nil=> simp [factors]
    | cons a l ih=> simp only [List.flatMap_cons,List.map_cons,List.prod_cons,factors_append,ih]
  rw [gen,Finset.prod_map_toList]

private theorem one_block {R : Type*} [CommRing R] (A:Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ)
    (i j : Fin m) (cap:(differences (A i) (A j)).card ≤ w i j) :
    factors (1:R) (block A w i j)=((X j:MvPolynomial (Fin m) R)-X i)^(w i j) := by
  have gen (l:List (Fin N)) :
      factors (1:R) (l.map fun d : Fin N=>⟨i,j,d.val⟩)=((X j:MvPolynomial (Fin m) R)-X i)^l.length := by
    induction l with
    | nil => simp [factors]
    | cons e l ih => simp [factors,ih,pow_succ',sub_eq_add_neg]
  unfold block
  rw [gen]
  congr 1
  simp only [List.length_append,Finset.length_toList,List.length_replicate]
  omega

private theorem homogeneous {ι R : Type*} [CommRing R] (z:R) (s:List (Link ι)) :
    (factors z s).IsHomogeneous s.length := by
  induction s with
  | nil => exact isHomogeneous_one _ _
  | cons e s ih =>
    have h: (X e.dst+C (-(z^e.gap)) * X e.src : MvPolynomial ι R).IsHomogeneous 1 :=
      (isHomogeneous_X R e.dst).add ((isHomogeneous_X R e.src).C_mul _)
    simpa only [factors,List.length_cons,Nat.add_comm] using h.mul ih

/-- The only algebraic calculation needed here is an ordinary integer coefficient,
which depends on the number of rows and the pair weights alone. -/
theorem pack_by_coefficient {p : ℕ} [Fact p.Prime] (a : ℕ) [NeZero (p^(a+1))]
    (A L : Fin m → Finset (Fin (p^(a+1)))) (w:Fin m→Fin m→ℕ) (t:Fin m→₀ℕ)
    (cover:∀i j,i < j→(differences (A i) (A j)).card ≤ w i j)
    (unit:¬(p:ℤ)∣(∏i:Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) ℤ)-X i)^(w i j)).coeff t)
    (room:∀i,t i<(L i).card) :
    ∃ x : Fin m→Fin (p^(a+1)),(∀i,x i∈L i) ∧
      ∀i j,i < j→∀u∈A i,∀v∈A j,u+x i≠v+x j := by
  classical
  let es := links A w
  have spec : factors (1:ℤ) es=∏i:Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) ℤ)-X i)^(w i j) := by
    unfold es links
    rw [flat]
    apply prod_congr rfl; intro i _
    rw [flat]
    apply prod_congr rfl; intro j hj
    exact one_block A w i j (cover _ _ (mem_Ioi.mp hj))
  have h : ¬(p:ℤ)∣(factors (1:ℤ) es).coeff t := by rwa [spec]
  have degree : es.length=t.degree := by
    by_contra ne
    apply h
    rw [(homogeneous (1:ℤ) es).coeff_eq_zero (Ne.symm ne)]
    exact dvd_zero _
  apply row_lists a A L es t degree h _ room
  intro i j hij u hu v hv
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp, List.mem_flatMap.mpr ⟨j,by simpa using hij,?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨u-v,List.mem_append_left _ ?_,rfl⟩
  exact Finset.mem_toList.mpr (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩)
end ToroidalPrimePowerCoeff

namespace ToroidalPrimePowerVandermonde
open Finset MvPolynomial

noncomputable def constantIndex (m d : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _=> d)
@[simp] theorem constantIndex_apply (m d : ℕ) (i:Fin m) : constantIndex m d i=d := rfl

noncomputable def mat (R : Type*) [CommRing R] (m q : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
  fun i j=> X j^(q*i.val)

private theorem det_mat (R : Type*) [CommRing R] (m q : ℕ) :
    (mat R m q).det=∏i:Fin m,∏j∈Ioi i,((X j : MvPolynomial (Fin m) R)^q-X i^q) := by
  have eq : mat R m q=(Matrix.vandermonde fun i : Fin m=>(X i : MvPolynomial (Fin m) R)^q).transpose := by
    ext i j
    simp [mat,Matrix.vandermonde_apply,pow_mul]
  rw [eq,Matrix.det_transpose,Matrix.det_vandermonde]

private theorem atom {R:Type*} [CommRing R] {m q:ℕ} (pos:0 < q) (s u:Equiv.Perm (Fin m)) :
    ((∏i:Fin m,(mat R m q) (s i) i)*
      (∏i:Fin m,((mat R m q).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id) (u i) i)).coeff
      (constantIndex m (q*(m-1))) = if s=u then 1 else 0 := by
  classical
  simp only [mat,Matrix.submatrix_apply,id_eq,←Finset.prod_mul_distrib,←pow_add,coeff_prod_X_pow]
  have equiv :
      (constantIndex m (q*(m-1))=Finsupp.indicator univ
        (fun (i:Fin m) _=> q*(s i).val+q*(Fin.revPerm (u i)).val)) ↔ s=u := by
    constructor
    · intro eq
      apply Equiv.ext
      intro i
      have h := DFunLike.congr_fun eq i
      simp only [constantIndex_apply,Finsupp.indicator_of_mem,mem_univ,Fin.revPerm_apply,Fin.val_rev] at h
      rw [←Nat.mul_add] at h
      have ne := Nat.eq_of_mul_eq_mul_left pos h
      exact Fin.ext (by have ou: (u i).val < m := (u i).isLt;omega)
    · rintro rfl
      ext i
      simp only [constantIndex_apply,Finsupp.indicator_of_mem,mem_univ,Fin.revPerm_apply,Fin.val_rev]
      rw [←Nat.mul_add]
      congr 1
      have bound: (s i).val < m:=(s i).isLt
      omega
  simp only [equiv]

private theorem prod_coeff {R:Type*} [CommRing R] {m q:ℕ} (pos:0 < q) :
    (((mat R m q).det)*((mat R m q).submatrix (Fin.revPerm : Equiv.Perm (Fin m)) id).det).coeff
        (constantIndex m (q*(m-1)))=(m.factorial:R) := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',Finset.sum_mul]
  simp only [Finset.mul_sum,MvPolynomial.coeff_sum]
  calc
    _ = ∑s : Equiv.Perm (Fin m), ∑u : Equiv.Perm (Fin m), (if s=u then (1:R) else 0) := by
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro u _
      have sig (σ:Equiv.Perm (Fin m)) :
          ((Equiv.Perm.sign σ : ℤ):MvPolynomial (Fin m) R)=C ((Equiv.Perm.sign σ : ℤ):R) := by simp
      rw [sig s,sig u,mul_mul_mul_comm,←map_mul,MvPolynomial.coeff_C_mul,atom pos]
      by_cases e:s=u
      · subst u
        rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;> simp [h]
      · simp [e]
    _ = _ := by simp [Fintype.card_perm]

theorem central_nonzero {p m q:ℕ} [Fact p.Prime] (size:m < p) (pos:0 < q) :
    ((∏i:Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) (ZMod p))^q-X i^q))^2).coeff
      (constantIndex m (q*(m-1))) ≠ 0 := by
  classical
  rw [←det_mat]
  intro zero
  have all : ∀ k : ℕ, k < p → (k.factorial:ZMod p)≠0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro low
      rw [Nat.factorial_succ,Nat.cast_mul]
      apply mul_ne_zero _ (ih (by omega))
      intro eq
      exact (Nat.not_le_of_gt low) (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  have nonzero := all m size
  apply nonzero
  rw [←prod_coeff pos,Matrix.det_permute]
  have sig : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)):ℤ):MvPolynomial (Fin m) (ZMod p))=
      C ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ):ZMod p) := by simp
  rw [sig,mul_left_comm,←pow_two,MvPolynomial.coeff_C_mul,zero,mul_zero]

end ToroidalPrimePowerVandermonde

namespace ToroidalPrimePowerCoeff
open Finset MvPolynomial ToroidalPrimePowerVandermonde

/-- Uniform arbitrary-shape row lists on a prime-power cycle. Both the side
and the pair budget may exceed the underlying prime. -/
theorem uniform {m p:ℕ} [Fact p.Prime] (a b:ℕ) [NeZero (p^(a+1))]
    (rows:m < p) (A L:Fin m→Finset (Fin (p^(a+1))))
    (small:∀i j,i < j→(differences (A i) (A j)).card ≤ 2*(p^b))
    (many:∀i,p^b*(m-1)<(L i).card) :
    ∃ x:Fin m→Fin (p^(a+1)),(∀i,x i∈L i) ∧
      ∀i j,i < j→∀u∈A i,∀v∈A j,u+x i≠v+x j := by
  classical
  let q := p^b
  let t := constantIndex m (q*(m-1))
  let H : MvPolynomial (Fin m) ℤ := ∏i:Fin m,∏j∈Ioi i,(X j-X i)^(2*q)
  let V : MvPolynomial (Fin m) (ZMod p) := ∏i:Fin m,∏j∈Ioi i,(X j^q-X i^q)
  have eq : map (Int.castRingHom (ZMod p)) H = V^2 := by
    simp only [H,V,map_prod,map_pow,map_sub,map_X,←Finset.prod_pow]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    rw [Nat.mul_comm 2 q,pow_mul]
    congr 1
    exact sub_pow_expChar_pow_of_commute p b (Commute.all _ _)
  have good : ¬ (p:ℤ) ∣ H.coeff t := by
    intro divides
    have zero : ((H.coeff t : ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 divides
    have test : (V^2).coeff t = 0 := by
      rw [←eq,MvPolynomial.coeff_map]
      exact zero
    exact central_nonzero rows (pow_pos (Fact.out:p.Prime).pos b) test
  exact pack_by_coefficient a A L (fun _ _=>2*q) t small good many

end ToroidalPrimePowerCoeff

namespace ToroidalSide50MixedCoeff
open Finset MvPolynomial ToroidalPrimePowerCoeff
open ToroidalPrimePowerVandermonde
variable {m N : ℕ} [NeZero N]
private theorem root_add {N:ℕ} [NeZero N] {ζ:ℂ} (prim:IsPrimitiveRoot ζ N)
    (x y:Fin N) : ζ^(x+y).val=ζ^x.val*ζ^y.val := by
  let q:=x.val+y.val
  have h : ζ^(q%N)=ζ^q := by
    calc
      ζ^(q%N) = ζ^(q%N)*(ζ^N)^(q/N) := by simp [prim.pow_eq_one]
      _ = ζ^q := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  change ζ^(q%N)=ζ^x.val*ζ^y.val
  exact h.trans (pow_add ζ x.val y.val)

private noncomputable def block (A:Fin m→Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ) (i j : Fin m) : List (Link (Fin m)) :=
  let D:=A i j
  (D.toList++List.replicate (w i j-D.card) 0).map fun d : Fin N=>⟨i,j,d.val⟩
private noncomputable def links (A:Fin m→Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ) :=
  (univ : Finset (Fin m)).toList.flatMap fun i=>(Ioi i).toList.flatMap (fun j=> block A w i j)

private theorem factors_append {ι R : Type*} [CommRing R] (z:R) (s t:List (Link ι)) :
    factors z (s++t)=factors z s*factors z t := by
  induction s with
  | nil => simp [factors]
  | cons e s ih => simp [factors,ih,mul_assoc]

private theorem flat {α ι R : Type*} [CommRing R] (u:R) (s:Finset α) (b:α→List (Link ι)) :
    factors u (s.toList.flatMap b)=∏i∈s,factors u (b i) := by
  have gen (l:List α) : factors u (l.flatMap b)=(l.map (fun i=> factors u (b i))).prod := by
    induction l with
    | nil=> simp [factors]
    | cons a l ih=> simp only [List.flatMap_cons,List.map_cons,List.prod_cons,factors_append,ih]
  rw [gen,Finset.prod_map_toList]

private theorem one_block {R : Type*} [CommRing R] (A:Fin m→Fin m→Finset (Fin N)) (w:Fin m→Fin m→ℕ)
    (i j : Fin m) (cap:(A i j).card ≤ w i j) :
    factors (1:R) (block A w i j)=((X j:MvPolynomial (Fin m) R)-X i)^(w i j) := by
  have gen (l:List (Fin N)) :
      factors (1:R) (l.map fun d : Fin N=>⟨i,j,d.val⟩)=((X j:MvPolynomial (Fin m) R)-X i)^l.length := by
    induction l with
    | nil => simp [factors]
    | cons e l ih => simp [factors,ih,pow_succ',sub_eq_add_neg]
  unfold block
  rw [gen]
  congr 1
  simp only [List.length_append,Finset.length_toList,List.length_replicate]
  omega

private theorem homogeneous {ι R : Type*} [CommRing R] (z:R) (s:List (Link ι)) :
    (factors z s).IsHomogeneous s.length := by
  induction s with
  | nil => exact isHomogeneous_one _ _
  | cons e s ih =>
    have h: (X e.dst+C (-(z^e.gap)) * X e.src : MvPolynomial ι R).IsHomogeneous 1 :=
      (isHomogeneous_X R e.dst).add ((isHomogeneous_X R e.src).C_mul _)
    simpa only [factors,List.length_cons,Nat.add_comm] using h.mul ih

/-- The only algebraic calculation needed here is an ordinary integer coefficient,
which depends on the number of rows and the pair weights alone. -/
theorem pack_by_coefficient {p : ℕ} [Fact p.Prime] (a : ℕ) [NeZero (p^(a+1))]
    (A : Fin m→Fin m→Finset (Fin (p^(a+1)))) (L : Fin m → Finset (Fin (p^(a+1)))) (w:Fin m→Fin m→ℕ) (t:Fin m→₀ℕ)
    (cover:∀i j,i < j→(A i j).card ≤ w i j)
    (unit:¬(p:ℤ)∣(∏i:Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) ℤ)-X i)^(w i j)).coeff t)
    (room:∀i,t i<(L i).card) :
    ∃ x : Fin m→Fin (p^(a+1)),(∀i,x i∈L i) ∧
      ∀i j,i < j→x j-x i∉A i j := by
  classical
  let es := links A w
  have spec : factors (1:ℤ) es=∏i:Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) ℤ)-X i)^(w i j) := by
    unfold es links
    rw [flat]
    apply prod_congr rfl; intro i _
    rw [flat]
    apply prod_congr rfl; intro j hj
    exact one_block A w i j (cover _ _ (mem_Ioi.mp hj))
  have h : ¬(p:ℤ)∣(factors (1:ℤ) es).coeff t := by rwa [spec]
  have degree : es.length=t.degree := by
    by_contra ne
    apply h
    rw [(homogeneous (1:ℤ) es).coeff_eq_zero (Ne.symm ne)]
    exact dvd_zero _
  have pos : 0 < p^(a+1) := pow_pos (Fact.out:p.Prime).pos _
  obtain ⟨ζ, prim⟩ : ∃ ζ:ℂ, IsPrimitiveRoot ζ (p^(a+1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt pos)⟩
  obtain ⟨x,on,avoid⟩ := offsets a prim es t degree h L room
  refine ⟨x,on,fun i j hij bad=>?_⟩
  let d := x j-x i
  have seen : (⟨i,j,d.val⟩ : Link (Fin m))∈es := by
    apply List.mem_flatMap.mpr
    refine ⟨i,by simp,List.mem_flatMap.mpr ⟨j,by simpa using hij,?_⟩⟩
    exact List.mem_map.mpr ⟨d,List.mem_append_left _ (Finset.mem_toList.mpr bad),rfl⟩
  apply avoid ⟨i,j,d.val⟩ seen
  change ζ^(x j).val=ζ^d.val*ζ^(x i).val
  have offsetsEq : x j=d+x i := (sub_add_cancel _ _).symm
  exact (congrArg (fun z:Fin (p^(a+1))=>ζ^z.val) offsetsEq).trans (root_add prim _ _)

theorem uniform {m p:ℕ} [Fact p.Prime] (a b:ℕ) [NeZero (p^(a+1))]
    (rows:m < p) (A:Fin m→Fin m→Finset (Fin (p^(a+1)))) (L:Fin m→Finset (Fin (p^(a+1))))
    (small:∀i j,i < j→(A i j).card ≤ 2*(p^b))
    (many:∀i,p^b*(m-1)<(L i).card) :
    ∃ x:Fin m→Fin (p^(a+1)),(∀i,x i∈L i) ∧
      ∀i j,i < j→x j-x i∉A i j := by
  classical
  let q := p^b
  let t := constantIndex m (q*(m-1))
  let H : MvPolynomial (Fin m) ℤ := ∏i:Fin m,∏j∈Ioi i,(X j-X i)^(2*q)
  let V : MvPolynomial (Fin m) (ZMod p) := ∏i:Fin m,∏j∈Ioi i,(X j^q-X i^q)
  have eq : map (Int.castRingHom (ZMod p)) H = V^2 := by
    simp only [H,V,map_prod,map_pow,map_sub,map_X,←Finset.prod_pow]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    rw [Nat.mul_comm 2 q,pow_mul]
    congr 1
    exact sub_pow_expChar_pow_of_commute p b (Commute.all _ _)
  have good : ¬ (p:ℤ) ∣ H.coeff t := by
    intro divides
    have zero : ((H.coeff t : ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 divides
    have test : (V^2).coeff t = 0 := by
      rw [←eq,MvPolynomial.coeff_map]
      exact zero
    exact central_nonzero rows (pow_pos (Fact.out:p.Prime).pos b) test
  exact pack_by_coefficient a A L (fun _ _=>2*q) t small good many


end ToroidalSide50MixedCoeff

/-! Horizontal placement for three large columns on a cyclic board.
The pair replacement and singleton completion arguments are adapted from the H3 proof. -/
namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
private def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



private theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card < Fintype.card K + 2) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

private theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (T i) (h₀ i)) (shift (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
  classical
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩

private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)

private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)

private theorem cost (B A Z : Finset K) :
    (forbidden B A Z).card ≤ Z.card*(diffs B A).card := by
  classical
  simpa [forbidden,shift] using
    (card_biUnion_le (s:=Z) (t:=fun z => shift (diffs B A) z))

private theorem avoids {A B Z : Finset K} {z w : K}
    (hz : z∉forbidden B A Z) (hw : w∈Z) :
    Disjoint (shift A z) (shift B w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,ea⟩ := mem_map.mp hy
  obtain ⟨b,hb,eb⟩ := mem_map.mp hy'
  change a+z=y at ea
  change b+w=y at eb
  apply hz
  apply mem_biUnion.mpr
  refine ⟨w,hw,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a)∈B ×ˢ A)
  · change b-a+w=z
    calc
      b-a+w=(b+w)-a := by abel
      _=(a+z)-a := by rw [ea,eb]
      _=z := by abel

private theorem count_diffs (A B : Finset K) (xs : List K)
    (cover : ∀ b∈B, ∀ a∈A, b-a∈xs.toFinset) :
    (diffs B A).card ≤ xs.length := by
  apply (Finset.card_le_card (t:=xs.toFinset) ?_).trans
  · exact List.toFinset_card_le _
  · rintro x hx
    obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp hx
    exact cover b (mem_product.mp hm).1 a (mem_product.mp hm).2

private theorem tri_tri (a b c : K) :
    (diffs {a,b,c} {a,b,c}).card ≤ 7 := by
  apply count_diffs _ _ [0,a-b,a-c,b-a,b-c,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp

private theorem tri_pair (a b c : K) :
    (diffs {a,b,c} {a,b}).card ≤ 5 := by
  apply count_diffs _ _ [0,a-b,b-a,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem pair_pair (a b : K) :
    (diffs {a,b} {a,b}).card ≤ 3 := by
  apply count_diffs _ _ [0,a-b,b-a]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- Reserve translates of one shape while avoiding specified offsets. -/
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j < k, X.card + j*(diffs A A).card < Fintype.card K) :
    ∃ Z : Finset K, Z.card=k ∧ (∀ z∈Z,z∉X) ∧
      ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (shift A z) (shift A w) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨Z,cz,clear,sep⟩ := ih (fun j hj => budget j (by omega))
    let bad := X ∪ forbidden A A Z
    have ub : bad.card < Fintype.card K := by
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add_left (cost A A Z) _).trans_lt
        (by simpa [cz] using budget k (Nat.lt_succ_self k)))
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
        (show bad.card < (univ : Finset K).card by simpa using ub)
    have hx : z∉X := fun mem => hz (mem_union_left _ mem)
    have hf : z∉forbidden A A Z := fun mem => hz (mem_union_right _ mem)
    have new (w) (hw : w∈Z) := avoids hf hw
    have fresh : z∉Z := by
      intro hold
      obtain ⟨a,ha⟩ := nonempty
      have hm : a+z∈shift A z := mem_map.mpr ⟨a,ha,rfl⟩
      exact disjoint_left.mp (new z hold) hm hm
    refine ⟨insert z Z,by rw [card_insert_of_notMem fresh,cz],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact hx
      · exact clear _ h
    · intro w hw u hu ne
      rcases mem_insert.mp hw with ew|hw0
      · subst w
        exact new _ ((mem_insert.mp hu).resolve_left ne.symm)
      · rcases mem_insert.mp hu with eu|hu0
        · subst u
          exact (new _ hw0).symm
        · exact sep _ hw0 _ hu0 ne

/-- The triple rows all use columns a,b,c. The preferred pairs all use a,b.
The remaining pairs may have any spacing. Every other row has at most one mark. -/
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card ≤ 1)
    (mass : (∑ i, (S i).card) ≤ Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card) < Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card < Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card ≤ 3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card ≤ 3
    omega
  obtain ⟨Zt,nt,_,tri_sep⟩ := reserve_shape C ∅ hC tr.card (fun j hj => by
    have d := Nat.mul_le_mul_left j (tri_tri a b c)
    simp only [card_empty,zero_add]
    change j*(diffs {a,b,c} {a,b,c}).card < Fintype.card K
    omega)
  let F := Zt.biUnion (shift C)
  have fcard : F.card ≤ 3*tr.card := by
    have t := card_biUnion_le (s:=Zt) (t:=shift C)
    have sumEq : (∑ z∈Zt, (shift C z).card) = Zt.card*C.card := by simp [shift]
    rw [sumEq,nt] at t
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left tr.card cc)
  let X := forbidden C A Zt
  have xc : X.card ≤ 5*tr.card := by
    have bound := (cost C A Zt).trans (Nat.mul_le_mul_left Zt.card (tri_pair a b c))
    simpa [X,nt,Nat.mul_comm] using bound
  obtain ⟨Zp,np,allowed,pair_sep⟩ := reserve_shape A X hA (old.card+todo.card) (fun j hj => by
    have d := Nat.mul_le_mul_left j (pair_pair a b)
    change X.card+j*(diffs {a,b} {a,b}).card < Fintype.card K
    omega)
  have outside (z : K) (hz : z∈Zp) : Disjoint (shift A z) F := by
    apply disjoint_left.mpr
    intro x hx hF
    obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hF
    exact disjoint_left.mp (avoids (allowed z hz) hw) hx hw'
  let E := Zp.map (Equiv.addRight a).toEmbedding
  have eq_edge (z : K) : edge (b-a) (z+a) = shift A z := by
    rw [← shape a b (z+a)]
    simp [A]
  have ecount : E.card=old.card+todo.card := by simpa [E] using np
  have esep : ∀ z∈E, ∀ w∈E, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w) := by
    intro z hz w hw ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change Disjoint (edge _ (u+a)) (edge _ (v+a))
    rw [eq_edge,eq_edge]
    exact pair_sep _ hu _ hv (fun e => ne (e ▸ rfl))
  have eavoid : ∀ z∈E, Disjoint (edge (b-a) z) F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change Disjoint (edge _ (u+a)) F
    rw [eq_edge]
    exact outside _ hu
  obtain ⟨hp,hpF,hpp⟩ := replace_pairs S a b old todo dp same pairs F E ecount esep eavoid
    (by omega)
  let e : tr ≃ Zt := Finset.equivOfCardEq nt.symm
  let ht (i : K) := if hi : i∈tr then (e ⟨i,hi⟩).val else 0
  have htz (i) (hi : i∈tr) : ht i∈Zt := by simpa [ht,hi] using (e ⟨i,hi⟩).property
  have subset (i) (hi : i∈tr) : shift (S i) (ht i) ⊆ F := by
    rw [triples i hi]
    exact fun x hx => mem_biUnion.mpr ⟨ht i,htz i hi,hx⟩
  let h (i : K) := if i∈tr then ht i else hp i
  apply finish S _ light mass h
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · simp only [h,if_pos hi,if_pos hj,triples i hi,triples j hj]
    apply tri_sep _ (htz _ hi) _ (htz _ hj)
    intro eq
    have ev : (e ⟨i,hi⟩).val=(e ⟨j,hj⟩).val := by simpa [ht,hi,hj] using eq
    exact ne (congrArg Subtype.val (e.injective (Subtype.ext ev)))
  · have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,hi,notj] using (hpF j hj).symm.mono_left (subset _ hi)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    simpa [h,noti,hj] using (hpF i hi).mono_right (subset _ hj)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,noti,notj] using hpp _ hi _ hj ne

end ToroidalThreeHorizontal

namespace ToroidalSide50Parity
open Finset ToroidalThreeHorizontal
abbrev K := Fin 50
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t

/-- At ten residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := if dot t t ≤ 2 then 1 else 5
  decide (t.length=L ∧ 0 < k ∧ L=2 ∧
    ((k<5 ∧ dot t t ≤ 10 ∧ dot t e+(k-1)*w<25) ∨
     (k=2 ∧ dot t t ≤ 4 ∧ dot t e+2<25) ∨
     (k=7 ∧ dot t t ≤ 2 ∧ dot t e+7<25) ∨
     (k=5 ∧ dot t t ≤ 4 ∧ dot t e+11<25)))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=> List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=> layer L (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer L old r) (s.biUnion (fun i=> layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=> layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide50Parity

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

/-- A difference set of size at most s+1 from two s-point sets, for s ≥ 3,
forces the ambient group to have a subgroup of order s or s+1. -/
theorem subgroup_order [Fintype K] {P Q : Finset K} {s : ℕ} (hp : P.card=s) (hq : Q.card=s)
    (hs : 3 ≤ s) (small : (diff P Q).card ≤ s+1) :
    ∃ h : ℕ, h ∣ Fintype.card K ∧ s ≤ h ∧ h ≤ s+1 := by
  obtain ⟨H,_,lower,total⟩ := difference_subgroup_budget (u:=s-1) hp hq (by omega) (by omega) (by omega) small
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K)] at dvd
  refine ⟨Nat.card H,dvd,lower,?_⟩
  by_contra! bad
  have upper := (Nat.mul_le_mul_right (s-1) (by omega : s+2 ≤ Nat.card H)).trans total
  have add := Nat.sub_add_cancel (show 1 ≤ s by omega)
  nlinarith only [upper,congrArg (fun a : ℕ => a*s) add,add,hs]

/-- The three growth cases used in the side-35 packing proof. -/
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd

end ToroidalSide35Difference

namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

/-- Pack repeated copies of one pair together with pairs of arbitrary differences. -/
theorem mixed_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (length : 3*(old.card+todo.card) ≤ Fintype.card K)
    (space : 2*old.card+4*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨Z,cz,sep⟩ := reserve (b-a) _ length
  obtain ⟨h,_,works⟩ := replace_pairs R a b old todo split same pairs ∅ Z cz sep
    (by simp) (by simp only [card_empty,cz]; omega)
  exact ⟨h,works⟩

end ToroidalReservedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalSide50Parity
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=> x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=> x.val%L)]
  simp [Nat.mod_lt _ hL]

/-- The occupied counts increase coordinate by coordinate by the batch size
times its common count vector. -/
theorem counts_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (t : List ℕ) (len : t.length=L)
    (away : ∀i∈s,Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (A i) (A j)) (shape : ∀i∈s,counts L (A i)=t) :
    counts L (old∪s.biUnion A)=advance (counts L old) t s.card := by
  apply List.ext_getElem
  · simp [advance,counts_length,len]
  · intro r hr ht
    have lo : r < L := by simpa only [counts_length] using hr
    have tr : r < t.length := by omega
    have atR (i) (hi:i∈s) : (layer L (A i) r).card=t[r] := calc
      _ = (counts L (A i))[r]'(by simpa only [counts_length] using lo) := by simp [counts]
      _ = t[r] := List.getElem_of_eq (shape i hi) _
    simp only [advance,List.getElem_zipWith,counts,List.getElem_map,List.getElem_range]
    rw [layer_grow L old s A away apart r,sum_congr rfl atR,sum_const,nsmul_eq_mul]
    simp

/-- Each permitted batch can be placed with the requested final orientation.
The executor handles the order and all occupied classes across batches. -/
def Batches (L : ℕ) (R : K→Finset K) := ∀(s : Finset K) (old : Finset K) (t : List ℕ),
  (∀i∈s,canon (counts L (R i))=canon t) →
  permitted L (counts L old) t s.card=true →
  ∃h : K→K, (∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=> if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=> disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (moves : List Move) (ids : List K) (old : Finset K) (nd : ids.Nodup)
    (shape : ids.map (fun i=> canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=> canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=> canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=> shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=> separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=> canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=> ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide50Parity

namespace ToroidalSide50Parity
open Finset ToroidalThreeHorizontal

/-- Translate a filter through a bijective rotation using its residue formula. -/
theorem layer_card (L : ℕ) (A : Finset K) (h : K) (r q : ℕ)
    (formula : ∀x:K,(x+h).val%L=r ↔ x.val%L=q) :
    (layer L (shift A h) r).card=(layer L A q).card := by
  have eq : layer L (shift A h) r=shift (layer L A q) h := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,pr⟩:=mem_filter.mp hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(formula x).mp (e.symm ▸ pr)⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,e ▸ (formula x).mpr (mem_filter.mp hx).2⟩
  rw [eq]; exact card_map _

private theorem negative_coords (L : ℕ) (good : L=2) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 50 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=2) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 50 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 50 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=> min best (v.rotateLeft k)) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons k ks ih =>
      apply ih
      change v.IsRotated (min b (v.rotateLeft k))
      rcases min_choice b (v.rotateLeft k) with e|e
      · rwa [e]
      · rw [e,rotate]; exact ⟨k,rfl⟩
  exact go _ _ (.refl _)

/-- Matching canonical vectors determines an actual row rotation. -/
theorem orient_to (L : ℕ) (good : L=2) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1 < L := by omega
  have length : (counts L A).length=L := by simp [counts]
  have a := canon_rotation (counts L A) (by omega)
  have b := canon_rotation t (by omega)
  rw [eq] at a
  obtain ⟨k,rot⟩ := a.trans b.symm
  let q : Fin L := ⟨k%L,Nat.mod_lt _ (by omega)⟩
  refine ⟨_,(counts_rotate L good A q).trans ?_⟩
  change (counts L A).rotate (k%L)=t
  have e := List.rotate_mod (counts L A) k
  rw [length] at e
  exact e.trans rot

end ToroidalSide50Parity

namespace ToroidalSide50Parity
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev G := Fin 25
private def field (x : K) : G := Fin.ofNat 25 (x.val/2)
private def even (z : G) : K := Fin.ofNat 50 (2*z.val)
private theorem coord : ∀(x : K) (z : G),
    (x+even z).val%2=x.val%2 ∧ field (x+even z)=field x+z := by decide +kernel
private def pieces (A : Finset K) (r : Fin 2) := (layer 2 A r.val).image field
private def bad (A B : Finset K) : Finset G :=
  univ.biUnion (fun r : Fin 2=>((pieces A r)×ˢ(pieces B r)).image (fun z=> z.1-z.2))
private theorem bill (A B : Finset K) : (bad A B).card ≤ dot (counts 2 A) (counts 2 B) := by
  have cost : (bad A B).card ≤ ∑r : Fin 2,(layer 2 A r.val).card*(layer 2 B r.val).card := by
    apply card_biUnion_le.trans (sum_le_sum ?_)
    intro r _
    exact card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul card_image_le card_image_le))
  simpa [dot,counts,Fin.sum_univ_succ,List.range_succ,List.zipWith] using cost
private theorem hit {A B : Finset K} {x y : K} (hx : x∈A) (hy : y∈B) (e : x.val%2=y.val%2) :
    field x-field y∈bad A B := by
  let r : Fin 2 := ⟨y.val%2,Nat.mod_lt _ (by decide)⟩
  exact mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:G×G=> z.1-z.2)
    (mem_product.mpr ⟨mem_image_of_mem field (mem_filter.mpr ⟨hx,e⟩),
      mem_image_of_mem field (mem_filter.mpr ⟨hy,rfl⟩)⟩ :
        (field x,field y)∈(pieces A r)×ˢ(pieces B r))⟩
private theorem unchanged (A : Finset K) (z : G) : counts 2 (shift A (even z))=counts 2 A := by
  unfold counts
  apply List.map_congr_left
  intro r _
  exact layer_card 2 A (even z) r r (fun x=> by rw [(coord x z).1])
def Explicit : Prop := ∀(m : ℕ) (D : Fin m→Fin m→Finset (Fin 25)) (L : Fin m→Finset (Fin 25)),
    ((m=2 ∧ (∀i j,i < j→(D i j).card ≤ 4) ∧ (∀i,2<(L i).card)) ∨
     (m=7 ∧ (∀i j,i < j→(D i j).card ≤ 2) ∧ (∀i,7<(L i).card)) ∨
     (m=5 ∧ (∀i j,i < j→(D i j).card ≤ 4) ∧ (∀i,11<(L i).card))) →
    ∃u : Fin m→Fin 25,(∀i,u i∈L i) ∧ ∀i j,i < j→u j-u i∉D i j
theorem batch_of (explicit : Explicit) (R : K→Finset K) (s old : Finset K) (t : List ℕ)
    (same : ∀i∈s,canon (counts 2 (R i))=canon t)
    (ok : permitted 2 (counts 2 old) t s.card=true) :
    ∃h:K→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts 2 (shift (R i) (h i))=t := by
  classical
  obtain ⟨len,_,_,poss⟩ := of_decide_eq_true ok
  have orient (i : K) : ∃o:K, i∈s → counts 2 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 2 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o orientEq using orient
  let E := Fintype.equivFinOfCardEq (show Fintype.card s=s.card by simp)
  let A (i : Fin s.card) := shift (R (E.symm i).val) (o (E.symm i).val)
  let L (i : Fin s.card) := (bad old (A i))ᶜ
  let b : ℕ := if dot t t ≤ 2 then 0 else 1
  have form (i : Fin s.card) : counts 2 (A i)=t := orientEq _ (E.symm i).property
  have symm (u v : List ℕ) : dot u v=dot v u := by
    induction u generalizing v with
    | nil => cases v <;> rfl
    | cons a us ih => cases v with
      | nil => rfl
      | cons b vs => simp [dot,List.zipWith,Nat.mul_comm,show (List.zipWith (·*·) us vs).sum=(List.zipWith (·*·) vs us).sum from ih vs]
  have many (W : ℕ) (width : dot t (counts 2 old)+W<25) (i : Fin s.card) : W<(L i).card := by
    have cost:=bill old (A i)
    rw [form,symm (counts 2 old)] at cost
    change _<((bad old (A i))ᶜ).card
    rw [card_compl,Fintype.card_fin]
    omega
  have rel (W : ℕ) (small : dot t t ≤ W) (i j : Fin s.card) (_ : i < j) : (bad (A i) (A j)).card ≤ W := by
    have cost:=bill (A i) (A j)
    rw [form,form] at cost
    exact cost.trans small
  obtain ⟨u,on,apart⟩ : ∃u : Fin s.card→G,(∀i,u i∈L i) ∧
      ∀i j,i < j→u j-u i∉bad (A i) (A j) := by
    rcases poss with ⟨limit,sqr,avail⟩|special
    · have small : dot t t ≤ 2*(5^b) := by by_cases c : dot t t ≤ 2 <;> simp [b,c] <;> omega
      have fee : 5^b=(if dot t t ≤ 2 then 1 else 5) := by by_cases c : dot t t ≤ 2 <;> simp [b,c]
      exact ToroidalSide50MixedCoeff.uniform (p:=5) 1 b limit (fun i j=> bad (A i) (A j)) L
        (rel _ small) (many _ (by rwa [fee,Nat.mul_comm (if dot t t ≤ 2 then 1 else 5)]))
    · apply explicit s.card (fun i j=> bad (A i) (A j)) L
      rcases special with ⟨count,small,width⟩|⟨count,small,width⟩|⟨count,small,width⟩
      · exact Or.inl ⟨count,rel _ small,many _ width⟩
      · exact Or.inr (Or.inl ⟨count,rel _ small,many _ width⟩)
      · exact Or.inr (Or.inr ⟨count,rel _ small,many _ width⟩)
  let v (i : K) := if hi:i∈s then o i+even (u (E ⟨i,hi⟩)) else 0
  have row (i : s) : shift (R i.val) (v i.val)=shift (A (E i)) (even (u (E i))) := by
    rw [ToroidalLinkedPairs.shift_twice]
    simp [A,v,i.property]
  have sep (i j : Fin s.card) (lt : i < j) :
      Disjoint (shift (A i) (even (u i))) (shift (A j) (even (u j))) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    obtain ⟨y,hy,f⟩ := mem_map.mp hz'
    change x+even (u i)=z at e
    change y+even (u j)=z at f
    have sameR : x.val%2=y.val%2 := (coord x (u i)).1.symm.trans ((congrArg (fun t:K=> t.val%2) (e.trans f.symm)).trans (coord y (u j)).1)
    have sameF : field x+u i=field y+u j := (coord x _).2.symm.trans ((congrArg field (e.trans f.symm)).trans (coord y _).2)
    apply apart i j lt
    have eq : u j-u i=field x-field y := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using sameF.symm)
    rw [eq]
    exact hit hx hy sameR
  refine ⟨v,?_,?_,?_⟩
  · intro i hi
    let a : s := ⟨i,hi⟩
    rw [row a]
    apply disjoint_left.mpr
    intro z hz hx
    obtain ⟨x,ax,e⟩ := mem_map.mp hx
    change x+even (u (E a))=z at e
    have cost := hit hz ax (e ▸ (coord x (u (E a))).1)
    have eq : field z-field x=u (E a) := by rw [←e,(coord x _).2];abel
    exact mem_compl.mp (on (E a)) (eq ▸ cost)
  · intro i hi j hj ne
    let a : s:=⟨i,hi⟩
    let b : s:=⟨j,hj⟩
    rw [row a,row b]
    rcases lt_or_gt_of_ne (show E a≠E b from fun e=> ne (congrArg Subtype.val (E.injective e))) with l|g
    · exact sep _ _ l
    · exact (sep _ _ g).symm
  · intro i hi
    rw [row (⟨i,hi⟩ : s),unchanged,form]
end ToroidalSide50Parity

namespace ToroidalSide50Parity
open Finset
def ordered (p t a b : ℕ) : List (List ℕ) :=
  (List.replicate a [0,2]++List.replicate (p-a) [1,1]) ++
  (List.replicate b [0,3]++List.replicate (t-b) [1,2])
def tag (R : K→Finset K) (i : K) := canon (counts 2 (R i))
noncomputable def pureCount (R : K→Finset K) (P : Finset K) :=
  ((P.toList.map (tag R)).filter (fun x=> x.head?=some 0)).length
theorem pureCount_le (R : K→Finset K) (P : Finset K) : pureCount R P ≤ P.card := by
  simpa [pureCount] using (List.length_filter_le (fun x:List ℕ=> decide (x.head?=some 0)) (P.toList.map (tag R)))
private theorem classify (A : Finset K) (r : ℕ) (sz : A.card=r) (size : r=2 ∨ r=3) :
    canon (counts 2 A)=[0,r] ∨ canon (counts 2 A)=[1,r-1] := by
  let l := counts 2 A
  have len : l.length=2 := counts_length _ _
  have total : l.sum=r := (counts_sum 2 (by decide) A).trans sz
  change canon l=_ ∨ canon l=_
  have aux (x y : ℕ) (h : x+y=r) : canon [x,y]=[0,r] ∨ canon [x,y]=[1,r-1] := by
    have hx : x ≤ 3 := by omega
    have hy : y ≤ 3 := by omega
    rcases size with rfl|rfl <;> interval_cases x <;> interval_cases y <;> first | decide | omega
  match l,len,total with
  | [x,y],_,h=> exact aux x y (by simpa using h)
  | [],hl,_=> simp at hl
  | [_],hl,_=> simp at hl
  | _::_::_::_ ,hl,_=> simp at hl
private theorem sorted (l : List (List ℕ)) (r : ℕ)
    (all : ∀z∈l,z=[0,r] ∨ z=[1,r-1]) :
    l.Perm (List.replicate ((l.filter (fun x=> x.head?=some 0)).length) [0,r] ++
      List.replicate (l.length-(l.filter (fun x=> x.head?=some 0)).length) [1,r-1]) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have tail := ih (fun x hx=> all x (List.mem_cons_of_mem _ hx))
    let a := (l.filter (fun x=> x.head?=some 0)).length
    have le : a ≤ l.length := List.length_filter_le _ _
    rcases all z List.mem_cons_self with eq|eq <;> subst z
    · simpa [List.filter_cons,List.replicate_succ,Nat.succ_sub_succ_eq_sub] using tail.cons [0,r]
    · have eq : l.length+1-a=(l.length-a)+1 := by omega
      have go := (tail.cons [1,r-1]).trans
        (List.perm_middle (l₁:=List.replicate a [0,r]) (l₂:=List.replicate (l.length-a) [1,r-1]) (a:=[1,r-1])).symm
      simp [List.filter_cons]
      change ([1,r-1]::l).Perm (List.replicate a [0,r]++List.replicate (l.length+1-a) [1,r-1])
      rw [eq,List.replicate_succ]
      exact go
theorem place_of (explicit : Explicit) (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3)
    (cert : ∃moves, (inventory moves).Perm (ordered P.card T.card (pureCount R P) (pureCount R T)) ∧
      run 2 [0,0] moves=true) : ToroidalLinkedPairs.joint R (P∪T) := by
  obtain ⟨moves,eq,ok⟩ := cert
  have spec (S : Finset K) (r : ℕ) (all : ∀i∈S,(R i).card=r) (size : r=2 ∨ r=3) :
      (S.toList.map (tag R)).Perm (List.replicate (pureCount R S) [0,r] ++
        List.replicate (S.card-pureCount R S) [1,r-1]) := by
    have h := sorted (S.toList.map (tag R)) r (fun z hz=> by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact classify _ _ (all _ (Finset.mem_toList.mp hi)) size)
    simpa [pureCount] using h
  have e := (spec P 2 pairs (Or.inl rfl)).append (spec T 3 triples (Or.inr rfl))
  let ids := P.toList++T.toList
  have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
    intro i hi j hj eu
    subst j
    exact disjoint_left.mp dis (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj)⟩
  have shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 2 (R i)))) := by
    apply eq.trans
    change (ordered P.card T.card (pureCount R P) (pureCount R T)).Perm ((P.toList++T.toList).map (tag R))
    rw [List.map_append]
    exact e.symm
  simpa [ids] using execute_with 2 R (batch_of explicit R) ids nd moves shapes ok
end ToroidalSide50Parity

namespace ToroidalSide50Explicit
open MvPolynomial
variable {m : ℕ}
abbrev Edge (m : ℕ) := Fin m × Fin m
noncomputable def poly : List (Edge m) → MvPolynomial (Fin m) ℤ
  | [] => 1
  | (i,j)::es => (X j-X i)*poly es

def digit (v : ℕ) (i : Fin m) := (v >>> (4*i.val)) % 16
noncomputable def idx (v : ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (digit v)
def blank (i : Fin m) (es : List (Edge m)) := es.all (fun e=> decide (i≠e.1 ∧ i≠e.2))

private theorem absent (es : List (Edge m)) (d : Fin m →₀ ℕ) (i : Fin m)
    (free : blank i es=true) (pos : d i≠0) : (poly es).coeff d=0 := by
  induction es generalizing d with
  | nil =>
    have ne : d≠0 := by intro eq; exact pos (eq ▸ rfl)
    simp [poly,coeff_one,Ne.symm ne]
  | cons edge es ih =>
    rcases edge with ⟨a,b⟩
    obtain ⟨ne,rest⟩:=Bool.and_eq_true_iff.mp free
    obtain ⟨ha,hb⟩:=of_decide_eq_true ne
    simp only [poly,sub_mul,coeff_sub,coeff_X_mul']
    have van (j : Fin m) (hj : i≠j) : (poly es).coeff (d-Finsupp.single j 1)=0 := by
      apply ih _ rest
      simpa [Finsupp.sub_apply,Finsupp.single_apply,Ne.symm hj,hj] using pos
    simp [van a ha,van b hb]

structure Cell where
  key : ℕ
  value : ℤ
  fromLeft : ℕ
  fromRight : ℕ
deriving Inhabited

def Valid (es : List (Edge m)) (table : Array Cell) : Prop :=
  ∀c∈table,(poly es).coeff (idx c.key)=c.value

private def reduced (v : ℕ) (j i : Fin m) :=
  digit v i - (if i=j then 1 else 0)

def term (es : List (Edge m)) (cut j : Fin m) (v pos : ℕ) (prev : Array Cell) : Option ℤ :=
  if digit v j=0 then some 0
  else if blank cut es && decide (0 < reduced v j cut) then some 0
  else do
    let c ← prev[pos]?
    if (List.finRange m).all (fun i=> decide (digit c.key i=reduced v j i)) then some c.value else none

theorem term_sound (es : List (Edge m)) (prev : Array Cell) (good : Valid es prev)
    (cut j : Fin m) (v pos : ℕ) (z : ℤ) (ok : term es cut j v pos prev=some z) :
    ((X j)*poly es).coeff (idx v)=z := by
  rw [coeff_X_mul']
  unfold term at ok
  by_cases zero : digit v j=0
  · simp only [zero,if_pos,Option.some.injEq] at ok
    rw [if_neg (show j∉(idx v : Fin m →₀ ℕ).support from fun h => Finsupp.mem_support_iff.mp h zero),←ok]
  have nz : (idx v : Fin m →₀ ℕ) j ≠ 0 := zero
  rw [if_pos (Finsupp.mem_support_iff.mpr nz)]
  simp only [zero,if_false] at ok
  have dec (i : Fin m) : (idx v-Finsupp.single j 1 : Fin m →₀ ℕ) i=reduced v j i := by
    simp [reduced,idx,Finsupp.sub_apply,Finsupp.single_apply,eq_comm]
  by_cases h : (blank cut es && decide (0 < reduced v j cut))=true
  · simp only [h,if_true,Option.some.injEq] at ok
    obtain ⟨blanked,pos'⟩:=Bool.and_eq_true_iff.mp h
    rw [←ok]
    exact absent _ _ cut blanked (by rw [dec];exact Nat.ne_of_gt (of_decide_eq_true pos'))
  rw [if_neg h] at ok
  cases get : prev[pos]? with
  | none => simp [get] at ok
  | some c =>
    rw [get] at ok
    change (if ((List.finRange m).all fun i=> decide (digit c.key i=reduced v j i)) then some c.value else none)=some z at ok
    split at ok
    next all =>
      have eq : (idx c.key : Fin m →₀ ℕ)=idx v-Finsupp.single j 1 := by
        ext i
        exact (of_decide_eq_true (List.all_eq_true.mp all i (List.mem_finRange i))).trans (dec i).symm
      rw [←eq]
      exact (good c (Array.mem_of_getElem? get)).trans (Option.some.inj ok)
    next => contradiction

def rowOK (es : List (Edge m)) (i j : Fin m) (prev : Array Cell) (c : Cell) : Bool :=
  match term es i i c.key c.fromLeft prev, term es i j c.key c.fromRight prev with
  | some a,some b => decide (b-a=c.value)
  | _,_ => false

theorem next (es : List (Edge m)) (i j : Fin m) (a b : Array Cell)
    (valid : Valid es a) (pass : b.toList.all (rowOK es i j a)=true) : Valid ((i,j)::es) b := by
  intro c hc
  have hit:=List.all_eq_true.mp pass c (by simpa using hc)
  unfold rowOK at hit
  cases hi : term es i i c.key c.fromLeft a with
  | none => simp [hi] at hit
  | some x =>
    cases hj : term es i j c.key c.fromRight a with
    | none => simp [hi,hj] at hit
    | some y =>
      simp only [hi,hj,decide_eq_true_eq] at hit
      simp only [poly,sub_mul,coeff_sub]
      rw [term_sound _ _ valid _ _ _ _ _ hj,term_sound _ _ valid _ _ _ _ _ hi,hit]

def base : Array Cell := #[⟨0,1,0,0⟩]
theorem base_good : Valid ([] : List (Edge m)) base := by
  intro c hc
  have eq : c=⟨0,1,0,0⟩ := by simpa [base] using hc
  subst c
  have hz : (idx 0 : Fin m →₀ ℕ)=0 := by ext i; simp [idx,digit,Nat.zero_shiftRight]
  rw [hz];simp [poly]

def readCell (w : ℕ) : Cell :=
  let a := (w >>> 28)%16777216
  ⟨w%268435456, (a/2:ℕ) * (if a%2=0 then (1:ℤ) else -1), (w >>> 52)%16384,w >>> 66⟩
end ToroidalSide50Explicit

namespace ToroidalSide50Explicit.Two
def e3 : List (Edge 2) := (0,1)::[]
def v3 : Array Cell := (#[0x20000010,0x30000001]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests3 : v3.toList.all (rowOK [] (0:Fin 2) 1 base)=true := by decide +kernel
theorem good3 : Valid e3 v3 := next _ _ _ _ _ base_good tests3
end ToroidalSide50Explicit.Two

namespace ToroidalSide50Explicit.Two
def e2 : List (Edge 2) := (0,1)::e3
def v2 : Array Cell := (#[0x20000020,0x40000000050000011,0x10000020000002]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests2 : v2.toList.all (rowOK e3 (0:Fin 2) 1 v3)=true := by decide +kernel
theorem good2 : Valid e2 v2 := next _ _ _ _ _ good3 tests2
end ToroidalSide50Explicit.Two

namespace ToroidalSide50Explicit.Two
def e1 : List (Edge 2) := (0,1)::e2
def v1 : Array Cell := (#[0x40000000070000021,0x80010000060000012]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests1 : v1.toList.all (rowOK e2 (0:Fin 2) 1 v2)=true := by decide +kernel
theorem good1 : Valid e1 v1 := next _ _ _ _ _ good2 tests1
end ToroidalSide50Explicit.Two

namespace ToroidalSide50Explicit.Two
def e0 : List (Edge 2) := (0,1)::e1
def v0 : Array Cell := (#[0x400000000c0000022]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests0 : v0.toList.all (rowOK e1 (0:Fin 2) 1 v1)=true := by decide +kernel
theorem good0 : Valid e0 v0 := next _ _ _ _ _ good1 tests0
end ToroidalSide50Explicit.Two

namespace ToroidalSide50Explicit.Five
def e39 : List (Edge 5) := (3,4)::[]
def v39 : Array Cell := (#[0x20010000,0x30001000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests39 : v39.toList.all (rowOK [] (3:Fin 5) 4 base)=true := by decide +kernel
theorem good39 : Valid e39 v39 := next _ _ _ _ _ base_good tests39
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e38 : List (Edge 5) := (3,4)::e39
def v38 : Array Cell := (#[0x40000000050011000,0x10000020002000,0x20020000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests38 : v38.toList.all (rowOK e39 (3:Fin 5) 4 v39)=true := by decide +kernel
theorem good38 : Valid e38 v38 := next _ _ _ _ _ good39 tests38
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e37 : List (Edge 5) := (3,4)::e38
def v37 : Array Cell := (#[0x40000000060012000,0x10000030003000,0x20000070021000,0x80000000020030000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests37 : v37.toList.all (rowOK e38 (3:Fin 5) 4 v38)=true := by decide +kernel
theorem good37 : Valid e37 v37 := next _ _ _ _ _ good38 tests37
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e36 : List (Edge 5) := (3,4)::e37
def v36 : Array Cell := (#[0x40000000090013000,0x200000c0022000,0x80030000090031000,0x10000020004000,0xc0000000020040000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests36 : v36.toList.all (rowOK e37 (3:Fin 5) 4 v37)=true := by decide +kernel
theorem good36 : Valid e36 v36 := next _ _ _ _ _ good37 tests36
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e35 : List (Edge 5) := (2,4)::e36
def v35 : Array Cell := (#[0x90023000,0x80013100,0x3200,0x400000000c0032000,0x100000d0022100,0x12200,0x2300,0x20000080031100,0x21200,0x11300,0x1400,0x30200,0x20300,0x10400,0x500,0xc0000000020014000,0x30000030004100,0x80000000090041000,0x40000030040100,0x5000,0x100000000020050000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests35 : v35.toList.all (rowOK e36 (2:Fin 5) 4 v36)=true := by decide +kernel
theorem good35 : Valid e35 v35 := next _ _ _ _ _ good36 tests35
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e34 : List (Edge 5) := (2,4)::e35
def v34 : Array Cell := (#[0x90033000,0x40000000100023100,0x80010000090013200,0x100030000190032100,0x1400400000c0022200,0x180050000000012300,0x200070000090031200,0x240080000000021300,0x280090000000011400,0x3000b0000000030300,0x3400c0000000020400,0x3800d0000000010500,0x3c0000000020024000,0x4000f0000050014100,0xc00000000c0042000,0x1c0110000100041100,0x2c0120000020040200,0x4c0000000000015000,0x440000000090051000,0x480140000050050100,0x500000000020060000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests34 : v34.toList.all (rowOK e35 (2:Fin 5) 4 v35)=true := by decide +kernel
theorem good34 : Valid e34 v34 := next _ _ _ _ _ good35 tests34
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e33 : List (Edge 5) := (2,4)::e34
def v33 : Array Cell := (#[0x40000000180033100,0x80010000190023200,0x100030000240032200,0x1400400000d0022300,0x1c0060000080031300,0x200070000000021400,0x280090000000030400,0x2c00a0000000020500,0x300000000020034000,0x3400c0000070024100,0x90043000,0xc00e0000250042100,0x1800f0000190041200,0x240100000030040300,0x440000000000025000,0x3800000000c0052000,0x3c0120000180051100,0x400130000060050200,0x480000000090061000,0x4c0140000070060100]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests33 : v33.toList.all (rowOK e34 (2:Fin 5) 4 v34)=true := by decide +kernel
theorem good33 : Valid e33 v33 := next _ _ _ _ _ good34 tests33
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e32 : List (Edge 5) := (2,4)::e33
def v32 : Array Cell := (#[0x40000000310033200,0xc0020000310032300,0x140040000090031400,0x1c0060000000030500,0x240080000090034100,0xa0000200043100,0x800b0000480042200,0x1000c0000200041300,0x1800d0000020040400,0x380000000000035000,0x200000000020044000,0x280000000090053000,0x2c00f0000310052100,0x300100000310051200,0x340110000090050300,0x3c00000000c0062000,0x400120000200061100,0x4401300000c0060200]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests32 : v32.toList.all (rowOK e33 (2:Fin 5) 4 v33)=true := by decide +kernel
theorem good32 : Valid e32 v32 := next _ _ _ _ _ good33 tests32
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e31 : List (Edge 5) := (2,3)::e32
def v31 : Array Cell := (#[0x40000000000033300,0x80010000280032400,0xc0020000080031500,0x30000000030600,0x40000290034200,0x180050000280043200,0x1c0060000290042300,0x2000700001f0041400,0x80000030040500,0x100090000090035100,0x1400a00001e0044100,0x3000b0000290053100,0x3400c0000000052200,0x3800d0000280051300,0xe0000080050400,0x240000000000036000,0x280000000020045000,0x2c0000000090054000,0x3c00000000c0063000,0x4000f0000140062100,0x440100000150061200,0x1100000d0060300]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests31 : v31.toList.all (rowOK e32 (2:Fin 5) 3 v32)=true := by decide +kernel
theorem good31 : Valid e31 v31 := next _ _ _ _ _ good32 tests31
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e30 : List (Edge 5) := (2,3)::e31
def v30 : Array Cell := (#[0x40000000280033400,0x80010000210032500,0xc0020000090031600,0x40000280034300,0x180050000510043300,0x1c00600000a0042400,0x2000700001c0041500,0x100090000210035200,0x1400a00000a0044200,0x3000b0000280053200,0x3400c0000280052300,0x3800d0000210051400,0x2400f0000090036100,0x2801000001c0045100,0x2c0110000210054100,0x4c0120000080063100,0x500130000290062200,0x540140000080061300]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests30 : v30.toList.all (rowOK e31 (2:Fin 5) 3 v31)=true := by decide +kernel
theorem good30 : Valid e30 v30 := next _ _ _ _ _ good31 tests30
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e29 : List (Edge 5) := (2,3)::e30
def v29 : Array Cell := (#[0x40000000490033500,0x80010000180032600,0x30000000034400,0x1400400005a0043400,0x180050000120042500,0xc0070000480035300,0x1000800005b0044300,0x280090000000053300,0x2c00a0000490052400,0x1c00c0000190036200,0x2000d0000130045200,0x2400e0000480054200,0x4000f0000310063200,0x440100000300062300]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests29 : v29.toList.all (rowOK e30 (2:Fin 5) 3 v30)=true := by decide +kernel
theorem good29 : Valid e29 v29 := next _ _ _ _ _ good30 tests29
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e28 : List (Edge 5) := (2,3)::e29
def v28 : Array Cell := (#[0x40000000600033600,0x20000490034500,0x100030000490043500,0x80050000490035400,0xc0060000b40044400,0x200070000490053400,0x140090000600036300,0x1800a0000490045300,0x1c00b0000490054300,0x3400c0000600063300]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests28 : v28.toList.all (rowOK e29 (2:Fin 5) 3 v29)=true := by decide +kernel
theorem good28 : Valid e28 v28 := next _ _ _ _ _ good29 tests28
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e27 : List (Edge 5) := (1,4)::e28
def v27 : Array Cell := (#[0x600043600,0x40000000490044500,0x80000000490053500,0x20000480043510,0xc0000000490045400,0x100000000b40054400,0x40000b50044410,0x140000000490063400,0x50000480053410,0x43420,0x180000000600046300,0x1c0000000490055300,0x70000480045310,0x200000000490064300,0x80000480054310,0x44320,0x240000000600073300,0x90000610063310,0x53320,0x43330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests27 : v27.toList.all (rowOK e28 (1:Fin 5) 4 v28)=true := by decide +kernel
theorem good27 : Valid e27 v27 := next _ _ _ _ _ good28 tests27
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e26 : List (Edge 5) := (1,4)::e27
def v26 : Array Cell := (#[0x600053600,0x40000000490054500,0x80000000490063500,0xc0020000900053510,0x100000000490055400,0x140000000b40064400,0x180050001690054410,0x1c0000000490073400,0x200070000900063410,0x240080000490053420,0x280000000600056300,0x2c0000000490065300,0x3000b0000900055310,0x340000000490074300,0x3800d0000900064310,0x3c00e0000490054320,0x440100000c10073310,0x480110000600063320,0x4c0120000000053330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests26 : v26.toList.all (rowOK e27 (1:Fin 5) 4 v27)=true := by decide +kernel
theorem good26 : Valid e26 v26 := next _ _ _ _ _ good27 tests26
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e25 : List (Edge 5) := (1,4)::e26
def v25 : Array Cell := (#[0x600063600,0x40000000490064500,0x80000000490073500,0xc0020000d80063510,0x100000000490065400,0x140000000b40074400,0x1800500021d0064410,0x200070000d80073410,0x240080000d90063420,0x280000000600066300,0x2c0000000490075300,0x3000b0000d80065310,0x3800d0000d80074310,0x3c00e0000d90064320,0x440100001200073320,0x480110000610063330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests25 : v25.toList.all (rowOK e26 (1:Fin 5) 4 v26)=true := by decide +kernel
theorem good25 : Valid e25 v25 := next _ _ _ _ _ good26 tests25
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e24 : List (Edge 5) := (1,4)::e25
def v24 : Array Cell := (#[0x600073600,0x40000000490074500,0xc0020001200073510,0x100000000490075400,0x180050002d10074410,0x200070001b10073420,0x240000000600076300,0x2c00a0001200075310,0x3400c0001b10074320,0x3c00e0001810073330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests24 : v24.toList.all (rowOK e25 (1:Fin 5) 4 v25)=true := by decide +kernel
theorem good24 : Valid e24 v24 := next _ _ _ _ _ good25 tests24
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e23 : List (Edge 5) := (1,3)::e24
def v23 : Array Cell := (#[0x600074600,0x40000000490075500,0x80010001680074510,0xc0000000490076400,0x100030002890075410,0x140040001200074420,0x180000000600077300,0x1c0060000c00076310,0x200070002d10075320,0x240080000300074330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests23 : v23.toList.all (rowOK e24 (1:Fin 5) 3 v24)=true := by decide +kernel
theorem good23 : Valid e23 v23 := next _ _ _ _ _ good24 tests23
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e22 : List (Edge 5) := (1,3)::e23
def v22 : Array Cell := (#[0x600075600,0x40000000490076500,0x80010001b00075510,0xc0000000490077400,0x100030002410076410,0x140040003a80075420,0x1c0060000600077310,0x200070003910076320,0x240080003000075330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests22 : v22.toList.all (rowOK e23 (1:Fin 5) 3 v23)=true := by decide +kernel
theorem good22 : Valid e22 v22 := next _ _ _ _ _ good23 tests22
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e21 : List (Edge 5) := (1,3)::e22
def v21 : Array Cell := (#[0x600076600,0x40000000490077500,0x80010001f80076510,0x100030001f90077410,0x140040005e80076420,0x1c0060003f10077320,0x200070006900076330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests21 : v21.toList.all (rowOK e22 (1:Fin 5) 3 v22)=true := by decide +kernel
theorem good21 : Valid e21 v21 := next _ _ _ _ _ good22 tests21
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e20 : List (Edge 5) := (1,3)::e21
def v20 : Array Cell := (#[0x600077600,0x80010002400077510,0x100030007e00077420,0x18005000a800077330]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests20 : v20.toList.all (rowOK e21 (1:Fin 5) 3 v21)=true := by decide +kernel
theorem good20 : Valid e20 v20 := next _ _ _ _ _ good21 tests20
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e19 : List (Edge 5) := (1,2)::e20
def v19 : Array Cell := (#[0x600077700,0x40000001e00077610,0x80010005a00077520,0xc0020002a00077430]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests19 : v19.toList.all (rowOK e20 (1:Fin 5) 2 v20)=true := by decide +kernel
theorem good19 : Valid e19 v19 := next _ _ _ _ _ good20 tests19
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e18 : List (Edge 5) := (1,2)::e19
def v18 : Array Cell := (#[0x40000001800077710,0x80010003c00077620,0xc0020003010077530]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests18 : v18.toList.all (rowOK e19 (1:Fin 5) 2 v19)=true := by decide +kernel
theorem good18 : Valid e18 v18 := next _ _ _ _ _ good19 tests18
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e17 : List (Edge 5) := (1,2)::e18
def v17 : Array Cell := (#[0x40000002400077720,0x80010006c10077630]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests17 : v17.toList.all (rowOK e18 (1:Fin 5) 2 v18)=true := by decide +kernel
theorem good17 : Valid e17 v17 := next _ _ _ _ _ good18 tests17
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e16 : List (Edge 5) := (1,2)::e17
def v16 : Array Cell := (#[0x40000009010077730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests16 : v16.toList.all (rowOK e17 (1:Fin 5) 2 v17)=true := by decide +kernel
theorem good16 : Valid e16 v16 := next _ _ _ _ _ good17 tests16
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e15 : List (Edge 5) := (0,4)::e16
def v15 : Array Cell := (#[0x9010087730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests15 : v15.toList.all (rowOK e16 (0:Fin 5) 4 v16)=true := by decide +kernel
theorem good15 : Valid e15 v15 := next _ _ _ _ _ good16 tests15
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e14 : List (Edge 5) := (0,4)::e15
def v14 : Array Cell := (#[0x9010097730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests14 : v14.toList.all (rowOK e15 (0:Fin 5) 4 v15)=true := by decide +kernel
theorem good14 : Valid e14 v14 := next _ _ _ _ _ good15 tests14
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e13 : List (Edge 5) := (0,4)::e14
def v13 : Array Cell := (#[0x90100a7730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests13 : v13.toList.all (rowOK e14 (0:Fin 5) 4 v14)=true := by decide +kernel
theorem good13 : Valid e13 v13 := next _ _ _ _ _ good14 tests13
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e12 : List (Edge 5) := (0,4)::e13
def v12 : Array Cell := (#[0x90100b7730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests12 : v12.toList.all (rowOK e13 (0:Fin 5) 4 v13)=true := by decide +kernel
theorem good12 : Valid e12 v12 := next _ _ _ _ _ good13 tests12
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e11 : List (Edge 5) := (0,3)::e12
def v11 : Array Cell := (#[0x90100b8730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests11 : v11.toList.all (rowOK e12 (0:Fin 5) 3 v12)=true := by decide +kernel
theorem good11 : Valid e11 v11 := next _ _ _ _ _ good12 tests11
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e10 : List (Edge 5) := (0,3)::e11
def v10 : Array Cell := (#[0x90100b9730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests10 : v10.toList.all (rowOK e11 (0:Fin 5) 3 v11)=true := by decide +kernel
theorem good10 : Valid e10 v10 := next _ _ _ _ _ good11 tests10
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e9 : List (Edge 5) := (0,3)::e10
def v9 : Array Cell := (#[0x90100ba730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests9 : v9.toList.all (rowOK e10 (0:Fin 5) 3 v10)=true := by decide +kernel
theorem good9 : Valid e9 v9 := next _ _ _ _ _ good10 tests9
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e8 : List (Edge 5) := (0,3)::e9
def v8 : Array Cell := (#[0x90100bb730]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests8 : v8.toList.all (rowOK e9 (0:Fin 5) 3 v9)=true := by decide +kernel
theorem good8 : Valid e8 v8 := next _ _ _ _ _ good9 tests8
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e7 : List (Edge 5) := (0,2)::e8
def v7 : Array Cell := (#[0x90100bb830]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests7 : v7.toList.all (rowOK e8 (0:Fin 5) 2 v8)=true := by decide +kernel
theorem good7 : Valid e7 v7 := next _ _ _ _ _ good8 tests7
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e6 : List (Edge 5) := (0,2)::e7
def v6 : Array Cell := (#[0x90100bb930]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests6 : v6.toList.all (rowOK e7 (0:Fin 5) 2 v7)=true := by decide +kernel
theorem good6 : Valid e6 v6 := next _ _ _ _ _ good7 tests6
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e5 : List (Edge 5) := (0,2)::e6
def v5 : Array Cell := (#[0x90100bba30]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests5 : v5.toList.all (rowOK e6 (0:Fin 5) 2 v6)=true := by decide +kernel
theorem good5 : Valid e5 v5 := next _ _ _ _ _ good6 tests5
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e4 : List (Edge 5) := (0,2)::e5
def v4 : Array Cell := (#[0x90100bbb30]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests4 : v4.toList.all (rowOK e5 (0:Fin 5) 2 v5)=true := by decide +kernel
theorem good4 : Valid e4 v4 := next _ _ _ _ _ good5 tests4
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e3 : List (Edge 5) := (0,1)::e4
def v3 : Array Cell := (#[0x90100bbb40]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests3 : v3.toList.all (rowOK e4 (0:Fin 5) 1 v4)=true := by decide +kernel
theorem good3 : Valid e3 v3 := next _ _ _ _ _ good4 tests3
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e2 : List (Edge 5) := (0,1)::e3
def v2 : Array Cell := (#[0x90100bbb50]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests2 : v2.toList.all (rowOK e3 (0:Fin 5) 1 v3)=true := by decide +kernel
theorem good2 : Valid e2 v2 := next _ _ _ _ _ good3 tests2
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e1 : List (Edge 5) := (0,1)::e2
def v1 : Array Cell := (#[0x90100bbb60]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests1 : v1.toList.all (rowOK e2 (0:Fin 5) 1 v2)=true := by decide +kernel
theorem good1 : Valid e1 v1 := next _ _ _ _ _ good2 tests1
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Five
def e0 : List (Edge 5) := (0,1)::e1
def v0 : Array Cell := (#[0x90100bbb70]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests0 : v0.toList.all (rowOK e1 (0:Fin 5) 1 v1)=true := by decide +kernel
theorem good0 : Valid e0 v0 := next _ _ _ _ _ good1 tests0
end ToroidalSide50Explicit.Five

namespace ToroidalSide50Explicit.Seven
def e41 : List (Edge 7) := (5,6)::[]
def v41 : Array Cell := (#[0x21000000,0x30100000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests41 : v41.toList.all (rowOK [] (5:Fin 7) 6 base)=true := by decide +kernel
theorem good41 : Valid e41 v41 := next _ _ _ _ _ base_good tests41
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e40 : List (Edge 7) := (5,6)::e41
def v40 : Array Cell := (#[0x40000000051100000,0x10000020200000,0x22000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests40 : v40.toList.all (rowOK e41 (5:Fin 7) 6 v41)=true := by decide +kernel
theorem good40 : Valid e40 v40 := next _ _ _ _ _ good41 tests40
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e39 : List (Edge 7) := (4,6)::e40
def v39 : Array Cell := (#[0x120000,0x30000,0x1020000,0x41110000,0x10000030210000,0x40000000021200000,0x20000032010000,0x52100000,0x300000,0x80000000023000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests39 : v39.toList.all (rowOK e40 (4:Fin 7) 6 v40)=true := by decide +kernel
theorem good39 : Valid e39 v39 := next _ _ _ _ _ good40 tests39
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e38 : List (Edge 7) := (4,6)::e39
def v38 : Array Cell := (#[0x130000,0x10000000040000,0x40020000001030000,0x30000051120000,0x40000020220000,0x100050000051210000,0x80060000022020000,0xc0070000082110000,0x80000000310000,0x200000000001300000,0x140000000022200000,0x180090000053010000,0x1c0000000053100000,0x400000,0x240000000024000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests38 : v38.toList.all (rowOK e39 (4:Fin 7) 6 v39)=true := by decide +kernel
theorem good38 : Valid e38 v38 := next _ _ _ _ _ good39 tests38
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e37 : List (Edge 7) := (4,5)::e38
def v37 : Array Cell := (#[0x40000000000140000,0x10000000050000,0x20000001040000,0x80030000041130000,0x40000030230000,0xc0050000001220000,0x60000032030000,0x180070000072120000,0x100080000020320000,0x140090000051310000,0x1c00a0000062210000,0xb0000043020000,0x2c00c0000003110000,0x280000000022300000,0x300000000053200000,0x2000d0000000410000,0x240000000001400000,0xe0000034010000,0x380000000024100000,0x340000000000500000,0x5000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests37 : v37.toList.all (rowOK e38 (4:Fin 7) 5 v38)=true := by decide +kernel
theorem good37 : Valid e37 v37 := next _ _ _ _ _ good38 tests37
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e36 : List (Edge 7) := (4,5)::e37
def v36 : Array Cell := (#[0x40000000000150000,0x20000001050000,0x80030000051140000,0x40000020240000,0xc0050000041230000,0x60000022040000,0x180070000042130000,0x100080000050330000,0x140090000041320000,0x1c00a00000d2220000,0xb0000053030000,0x2c00c0000043120000,0x2800d0000042310000,0x3000e0000043210000,0x2000f0000020420000,0x240100000051410000,0x340000000022400000,0x380000000053300000,0x110000024020000,0x440120000054110000,0x480000000024200000,0x3c0130000000510000,0x400000000001500000,0x140000005010000,0x500000000005100000,0x10000000060000,0x4c0000000000600000,0x6000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests36 : v36.toList.all (rowOK e37 (4:Fin 7) 5 v37)=true := by decide +kernel
theorem good36 : Valid e36 v36 := next _ _ _ _ _ good37 tests36
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e35 : List (Edge 7) := (3,6)::e36
def v35 : Array Cell := (#[0x1150000,0x151000,0x10000001051000,0x52000,0x20000041141000,0x142000,0x1042000,0x43000,0x1132000,0x133000,0x1033000,0x34000,0xc0000000021240000,0x30000030241000,0x40000051231000,0x232000,0x1222000,0x223000,0x1123000,0x124000,0x1024000,0x25000,0x80000000052140000,0x50000032041000,0x60000052131000,0x2032000,0x2122000,0x2023000,0x1c0000000051330000,0x70000040331000,0x80000051321000,0x322000,0x1312000,0x313000,0x1213000,0x214000,0x1114000,0x115000,0x100000000042230000,0x900000c2221000,0x2212000,0x2113000,0x2014000,0x1015000,0x180000000043130000,0xa0000043031000,0xb0000053121000,0x3022000,0x3112000,0x3013000,0x250000,0x40000000002050000,0x340000,0x140000000023040000,0x200000000042320000,0xc0000052311000,0x2400000000d3220000,0xd0000053211000,0x300000000043310000,0x380000000021420000,0xe0000030421000,0xf0000041411000,0x412000,0x1402000,0x403000,0x1303000,0x304000,0x1204000,0x205000,0x2302000,0x2203000,0x2104000,0x1105000,0x3202000,0x3103000,0x3004000,0x2005000,0x430000,0x3c0000000052410000,0x100000032401000,0x110000043301000,0x400000000023400000,0x2c0000000044120000,0x120000034021000,0x130000044111000,0x4012000,0x4102000,0x4003000,0x280000000054030000,0x340000000044210000,0x140000034201000,0x440000000054300000,0x540000000001510000,0x150000000511000,0x160000001501000,0x502000,0x520000,0x580000000002500000,0x4c0000000055110000,0x170000005011000,0x180000005101000,0x5002000,0x480000000025020000,0x500000000025200000,0x16000,0x106000,0x1006000,0x160000,0x640000000001060000,0x190000000061000,0x610000,0x680000000001600000,0x1a0000000601000,0x5c0000000006010000,0x600000000006100000,0x1b0000006001000,0x7000,0x70000,0x700000,0x6c0000000007000000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests35 : v35.toList.all (rowOK e36 (3:Fin 7) 6 v36)=true := by decide +kernel
theorem good35 : Valid e35 v35 := next _ _ _ _ _ good36 tests35
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e34 : List (Edge 7) := (3,6)::e35
def v34 : Array Cell := (#[0x40000000001151000,0xc0020000001052000,0x140040000051142000,0x1c0060000001043000,0x240080000001133000,0x2c00a0000001034000,0x3400c0000051241000,0x3c00e0000041232000,0x440100000001223000,0x4c0120000001124000,0x540140000001025000,0x100160000082141000,0x180170000022042000,0x200180000042132000,0x280190000002033000,0x4801a0000002123000,0x5001b0000002024000,0x7401c0000081331000,0x7c01e0000041322000,0x840200000001313000,0x8c0220000001214000,0x940240000001115000,0x380260000092231000,0x4002700000d2222000,0x880280000002213000,0x900290000002114000,0xac02a0000002015000,0x6002c0000093131000,0x6402d0000053032000,0x6802e0000043122000,0x6c02f0000003023000,0xa40300000003113000,0xa80310000003014000,0xc80000000001250000,0x2150000,0x80330000002051000,0xd00000000001340000,0x300000000022240000,0x580000000053140000,0x5c0350000053041000,0x700000000052330000,0x780360000092321000,0x800370000042312000,0x980000000043230000,0x9c0380000183221000,0xa00390000043212000,0xcc0000000003050000,0xd80000000043320000,0xdc03a0000093311000,0xf003b0000051421000,0xf803d0000051412000,0x10003f0000001403000,0x1080410000001304000,0x1100430000001205000,0x1040450000002303000,0x10c0460000002204000,0x1200470000002105000,0x1180490000003203000,0x11c04a0000003104000,0x13004b0000003005000,0x1340000000001430000,0xec0000000022420000,0xf404e0000082411000,0xfc04f0000022402000,0x1140500000053302000,0x1380000000053410000,0x13c0510000053401000,0xb80520000094121000,0xbc0530000024022000,0xc00540000054112000,0xc40550000004013000,0x1280560000004103000,0x12c0570000004004000,0xb00000000044130000,0xb40580000084031000,0xe000000000d4220000,0xe40590000094211000,0x12405a0000024202000,0xd40000000024040000,0xe80000000044310000,0x14005b0000084301000,0x17405c0000001511000,0x17c05e0000001502000,0x1800000000001520000,0x1700000000002510000,0x1780610000002501000,0x1840000000003500000,0x1440000000024400000,0x1500620000085111000,0x1540630000005012000,0x1580640000005102000,0x15c0650000005003000,0x1480000000045120000,0x14c0660000055021000,0x1640000000045210000,0x1680670000055201000,0x1600000000055030000,0x16c0000000055300000,0x1a002b0000001016000,0x1a40480000001106000,0x1a804c0000002006000,0x1ac0000000001160000,0x1b406c0000001061000,0x1b00000000002060000,0x1b80000000001610000,0x1c006f0000001601000,0x1bc0000000002600000,0x1880000000056110000,0x18c0710000006011000,0x1900720000006101000,0x1940730000006002000,0x1980000000026020000,0x19c0000000026200000,0x1d006a0000001007000,0x1d40000000001070000,0x1d80000000001700000,0x1c40000000007010000,0x1c80000000007100000,0x1cc0770000007001000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests34 : v34.toList.all (rowOK e35 (3:Fin 7) 6 v35)=true := by decide +kernel
theorem good34 : Valid e34 v34 := next _ _ _ _ _ good35 tests34
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e33 : List (Edge 7) := (3,5)::e34
def v33 : Array Cell := (#[0x40000000001152000,0x10000001053000,0xc0020000041143000,0x30000001044000,0x140040000001134000,0x50000001035000,0x80060000001242000,0x100070000051233000,0x240080000001224000,0x280090000001125000,0x3000b0000072142000,0xc0000032043000,0x3800d0000052133000,0xe0000002034000,0x4000f0000002124000,0x100000002025000,0x1c0110000051332000,0x200120000051323000,0x500130000001314000,0x540140000001215000,0x3401600000c2232000,0x3c01700000c2223000,0x640180000002214000,0x680190000002115000,0x7001b0000043132000,0x1c0000043033000,0x7801d0000053123000,0x1e0000003024000,0x8001f0000003114000,0x200000003015000,0x210000001251000,0x8c0220000002151000,0x230000002052000,0x180240000051341000,0x2c0250000062241000,0x9c0260000003141000,0x270000043042000,0x580280000052331000,0x5c0290000052322000,0x6002a0000052313000,0x6c02b00000d3231000,0x7402c0000153222000,0x7c02d0000053213000,0x840000000001350000,0x880000000002250000,0xb80000000003150000,0x2e0000003051000,0x940000000022340000,0x980000000053240000,0xac0000000043330000,0xb002f0000143321000,0xb403000000c3312000,0x480310000081422000,0x4c0320000041413000,0xd00330000001404000,0xd40340000001305000,0xdc0360000002304000,0xe00370000002205000,0xe80390000003204000,0xec03a0000003105000,0x4403c0000081431000,0xa403d00000b2421000,0xa803e0000052412000,0xd803f0000032403000,0xe40400000043303000,0x900000000001440000,0xa00000000052430000,0xbc0000000043420000,0xc00410000053411000,0x1000420000003402000,0x11004300000a4122000,0x440000034023000,0x1180450000044113000,0x460000004014000,0x1200470000004104000,0x480000004005000,0x1280490000044131000,0x4a0000094032000,0x10c04b0000044221000,0x11404c0000044212000,0x11c04d0000034203000,0x1380000000024140000,0x4e0000034041000,0x1240000000044230000,0x12c00000000d4320000,0x13004f00000d4311000,0x1340500000074302000,0xc80510000051512000,0xcc0520000001503000,0xc40530000051521000,0xf80540000082511000,0xfc0550000022502000,0xf00000000001530000,0xf40000000022520000,0x1040000000053510000,0x1080560000053501000,0x13c0000000044410000,0x1400570000064401000,0x1640580000095112000,0x590000005013000,0x16c05a0000005103000,0x5b0000005004000,0x17405c0000095121000,0x5d0000045022000,0x16005e0000045211000,0x16805f0000045202000,0x1800000000055130000,0x600000045031000,0x1700000000045220000,0x1780000000045310000,0x17c0610000005301000,0x4050000,0x5040000,0x15c0000000024500000,0x1840000000055400000,0xa0000001026000,0x1880150000001116000,0x1a0000002016000,0x18c0350000001206000,0x1900380000002106000,0x3b0000003006000,0x1980650000001161000,0x660000001062000,0x1940000000001260000,0x19c0000000002160000,0x670000002061000,0x3060000,0x1440680000001611000,0x1480690000001602000,0x14c0000000001620000,0x1500000000002610000,0x15406a0000002601000,0x1580000000003600000,0x1b006b0000046111000,0x6c0000006012000,0x1b806d0000006102000,0x6e0000006003000,0x1bc0000000026120000,0x6f0000036021000,0x1ac0000000056210000,0x1b40700000036201000,0x6030000,0x1c00000000026300000,0x620000001017000,0x1c40630000001107000,0x640000002007000,0x1c80000000001170000,0x720000001071000,0x2070000,0x1a00000000001710000,0x1a40730000001701000,0x1a80000000002700000,0x1d00000000007110000,0x740000007011000,0x1d80750000007101000,0x760000007002000,0x7020000,0x1d40000000007200000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests33 : v33.toList.all (rowOK e34 (3:Fin 7) 5 v34)=true := by decide +kernel
theorem good33 : Valid e33 v33 := next _ _ _ _ _ good34 tests33
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e32 : List (Edge 7) := (3,5)::e33
def v32 : Array Cell := (#[0x40000000001153000,0xc0020000051144000,0x140040000001135000,0x80060000041243000,0x100070000041234000,0x240080000001225000,0x2c00a0000042143000,0x3400c0000042134000,0x3c00e0000002125000,0x1c0100000001333000,0x200110000041324000,0x4c0120000001315000,0x300140000112233000,0x3801500000d2224000,0x5c0160000002215000,0x640180000003133000,0x6c01a0000043124000,0x7401c0000003115000,0x1e0000001252000,0x8001f0000002152000,0x180210000041342000,0x2802200000d2242000,0x900230000043142000,0x500250000102332000,0x540260000102323000,0x580270000042314000,0x600280000103232000,0x680290000103223000,0x7002a0000043214000,0x7802b0000001351000,0x7c02c0000002251000,0xb802d0000003151000,0x8802f0000042341000,0x8c0300000043241000,0xa00310000113331000,0xa40320000293322000,0xa80330000113313000,0x4403400000d1423000,0x480350000051414000,0xdc0360000001405000,0xe40380000002305000,0xec03a0000003205000,0x4003c00000d1432000,0x9803d0000062422000,0x9c03e0000002413000,0xe003f0000022404000,0xe80400000053304000,0x840410000051441000,0x940420000002431000,0xc80430000103421000,0xcc0440000103412000,0x1000450000043403000,0x11c04600000d4123000,0x1240480000054114000,0x12c04a0000004105000,0x13404c00000d4132000,0x11804e0000064222000,0x12004f0000004213000,0x1280500000024204000,0x1480510000054141000,0x1300530000004231000,0x1380540000104321000,0x13c0550000104312000,0x1400560000044303000,0xd40570000081513000,0xd80580000001504000,0xd005900000c1522000,0xf805a00000d2512000,0xfc05b0000052503000,0xf005c0000081531000,0xf405d00000d2521000,0x11005e0000003511000,0x11405f0000043502000,0x1540600000114411000,0x15806100000d4402000,0x18c0620000085113000,0x1940640000005104000,0x19c06600000c5122000,0x18806800000d5212000,0x1900690000055203000,0x1ac06a0000085131000,0x19806c00000d5221000,0x1a006d0000005311000,0x1a406e0000045302000,0xac0000000001450000,0xb00000000002350000,0xb40000000003250000,0xbc0000000022440000,0xc00000000053340000,0xc40000000043430000,0x1bc0000000004150000,0x1440000000024240000,0x14c0000000044330000,0x1040000000001540000,0x1080000000052530000,0x10c0000000043520000,0x15000000000d4420000,0x1c00000000005140000,0x1a80000000055230000,0x1b00000000045320000,0x1800000000044510000,0x1840710000044501000,0x1b40000000045410000,0x1b80720000045401000,0x1c80000000055500000,0x1cc0090000001126000,0x1d00130000001216000,0x1d40170000002116000,0x1d80370000001306000,0x1dc0390000002206000,0x1e003b0000003106000,0x1e80790000001162000,0x1e407b0000001261000,0x1f407c0000002161000,0x1ec0000000001360000,0x1f00000000002260000,0x1f80000000003160000,0x15c07f0000051612000,0x1600800000001603000,0x1640810000051621000,0x1680820000082611000,0x16c0830000022602000,0x1700000000001630000,0x1740000000022620000,0x1780000000053610000,0x17c0840000053601000,0x1c40000000024600000,0x2180850000056112000,0x2200870000006103000,0x2280890000056121000,0x21408b0000086211000,0x21c08c0000026202000,0x2340000000006130000,0x2240000000026220000,0x22c0000000056310000,0x23008e0000056301000,0x2380000000026400000,0x23c0740000001117000,0x2400760000001207000,0x2440770000002107000,0x24c0920000001171000,0x2480000000001270000,0x2500000000002170000,0x1fc0950000001711000,0x2000960000001702000,0x2040000000001720000,0x2080000000002710000,0x20c0970000002701000,0x2100000000003700000,0x2640980000007111000,0x26c09a0000007102000,0x2700000000007120000,0x2600000000007210000,0x26809d0000007201000,0x2740000000007300000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests32 : v32.toList.all (rowOK e33 (3:Fin 7) 5 v33)=true := by decide +kernel
theorem good32 : Valid e32 v32 := next _ _ _ _ _ good33 tests32
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e31 : List (Edge 7) := (3,4)::e32
private def p31_0 : List ℕ := [0x40000000051154000,0x80010000041145000,0x100030000001244000,0x140040000051235000,0x1c0060000002144000,0x200070000052135000,0x280090000041334000,0x2c00a0000051325000,0x3400c0000042234000,0x3800d00000c2225000,0x4000f0000043134000,0x440100000053125000,0xc0120000041253000,0x180130000042153000,0x240140000051343000,0x300150000052243000,0x3c0160000053143000,0x600170000002333000,0x6401800000d2324000,0x6c01a0000003233000,0x7001b00000d3224000,0x5001d0000041352000,0x5401e00000d2252000,0x5801f0000043152000,0x5c02000000c2342000,0x6802100000c3242000,0x8c0220000193332000,0x900230000183323000]
private def p31_1 : List ℕ := [0x980250000081424000,0x9c0260000041415000,0xa00190000052315000,0xa401c0000053215000,0x9402a0000001433000,0xb002b0000072423000,0xb402c0000022414000,0xb802400000c3314000,0xa802f0000091442000,0xac0300000062432000,0xc80310000003422000,0xcc03200000d3413000,0xd40340000084124000,0xd80350000044115000,0xd00370000004133000,0xe40380000074223000,0xe80390000024214000,0xdc03b0000094142000,0xe003c0000064232000,0xf803d0000004322000,0xfc03e00000d4313000,0x1040400000091514000,0x410000001505000,0x2d0000032405000,0x2e0000043305000,0x1000420000051523000,0x1100430000082513000,0x440000042504000]
private def p31_2 : List ℕ := [0x330000053404000,0x1080450000041532000,0x10c0460000002522000,0x1200470000043512000,0x480000053503000,0x3a0000034205000,0x3f0000054304000,0x1280490000044412000,0x4a00000c4403000,0x13004b0000095114000,0x4c0000005105000,0x12c04d0000055123000,0x13c04e0000085213000,0x4f0000045204000,0x1340500000045132000,0x1380510000005222000,0x14c0520000045312000,0x530000055303000,0xbc0540000051451000,0x800550000042351000,0x840560000043251000,0xc00570000032441000,0x8805800000d3341000,0xc405900000c3431000,0xec05a0000054151000,0xf005b0000034241000,0xf405c00000c4331000,0x11405d0000081541000]
private def p31_3 : List ℕ := [0x11805e0000092531000,0x11c05f0000053521000,0x1240600000054421000,0x1400610000085141000,0x1440620000095231000,0x1480630000055321000,0x1940640000004511000,0x650000054502000,0x19c0660000005411000,0x670000055402000,0x1740000000001550000,0x15c0000000022450000,0x1600000000053350000,0x1780000000052540000,0x1640000000043440000,0x17c0000000043530000,0x16c0000000024250000,0x1700000000044340000,0x18000000000d4430000,0x1840000000005150000,0x1880000000055240000,0x18c0000000045330000,0x1900000000044520000,0x1980000000045420000,0x1a00000000055510000,0x680000045501000,0x1a40020000001136000,0x1a80050000001226000]
private def p31_4 : List ℕ := [0x1ac0080000002126000,0x1b000b0000001316000,0x1b400e0000002216000,0x1b80110000003116000,0x270000001406000,0x280000002306000,0x290000003206000,0x360000004106000,0x6f0000001163000,0x480700000001262000,0x4c0710000002162000,0x740720000001361000,0x780730000002261000,0x7c0740000003161000,0x1500000000001460000,0x1540000000002360000,0x1580000000003260000,0x1680000000004160000,0x1d80750000041613000,0x760000001604000,0x1d40770000001622000,0x1e40780000072612000,0x790000032603000,0x1dc07a0000051631000,0x1e007b0000062621000,0x1f407c0000003611000,0x7d0000043602000,0x1e80000000001640000]
private def p31_5 : List ℕ := [0x1ec0000000022630000,0x1f00000000053620000,0x1f80000000024610000,0x7e0000034601000,0x20007f0000046113000,0x800000006104000,0x1fc0810000006122000,0x20c0820000076212000,0x830000036203000,0x2040840000056131000,0x2080850000066221000,0x21c0860000006311000,0x870000046302000,0x2100000000006140000,0x2140000000026230000,0x2180000000056320000,0x2200000000026410000,0x880000036401000,0x2240690000001127000,0x22806a0000001217000,0x22c06b0000002117000,0x6c0000001307000,0x6d0000002207000,0x6e0000003107000,0x1bc08c0000001172000,0x1c008d0000001271000,0x1c408e0000002171000,0x1c80000000001370000]
private def p31_6 : List ℕ := [0x1cc0000000002270000,0x1d00000000003170000,0x24008f0000001712000,0x900000001703000,0x23c0910000001721000,0x24c0920000002711000,0x930000002702000,0x2440000000001730000,0x2480000000002720000,0x2500000000003710000,0x940000003701000,0x2580950000007112000,0x960000007103000,0x2540970000007121000,0x2640980000007211000,0x990000007202000,0x25c0000000007130000,0x2600000000007220000,0x2680000000007310000,0x9a0000007301000]
def v31 : Array Cell := ((p31_0++p31_1++p31_2++p31_3++p31_4++p31_5++p31_6).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_0 : p31_0.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_1 : p31_1.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_2 : p31_2.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_3 : p31_3.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_4 : p31_4.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_5 : p31_5.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert31_6 : p31_6.all (fun z=> rowOK e32 (3:Fin 7) 4 v32 (readCell z))=true := by decide +kernel
private theorem tests31 : v31.toList.all (rowOK e32 (3:Fin 7) 4 v32)=true := by
  simp only [v31,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert31_0,cert31_1,cert31_2,cert31_3,cert31_4,cert31_5,cert31_6,Bool.and_self]
theorem good31 : Valid e31 v31 := next _ _ _ _ _ good32 tests31
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e30 : List (Edge 7) := (3,4)::e31
def v30 : Array Cell := (#[0x40000000081155000,0xc0020000051245000,0x140040000052145000,0x1c0060000091335000,0x240080000082235000,0x2c00a0000093135000,0x800c0000051254000,0x1000d0000052154000,0x1800e0000081344000,0x2000f0000082244000,0x280100000083144000,0x4801100000d2334000,0x5001300000d3234000,0x380150000091353000,0x3c0160000082253000,0x400170000093153000,0x4401800000d2343000,0x4c01900000d3243000,0x6c01a0000303333000,0x7401c0000051425000,0x780120000082325000,0x7c0140000083225000,0x700200000081434000,0x880210000082424000,0x8c01b00000d3324000,0x800240000081443000,0x8402500000d2433000,0x9c02600000d3423000,0xa40280000054125000,0xa002a0000084134000,0xb002b0000084224000,0xa802d0000084143000,0xac02e00000d4233000,0xc002f00000d4323000,0xc80310000081515000,0xcc0220000052415000,0xd00230000093315000,0xc40350000051524000,0xdc0360000052514000,0xe00270000083414000,0xd40390000091533000,0xd803a0000082523000,0xf003b0000093513000,0xf402c0000054215000,0xf80300000084314000,0x10003f0000084413000,0x1080410000085115000,0x1040430000055124000,0x1140440000055214000,0x10c0460000095133000,0x1100470000085223000,0x1240480000095313000,0x9004a0000051452000,0x6004b0000082352000,0x6404c0000083252000,0x9404d0000082442000,0x6804e00000d3342000,0x9804f00000d3432000,0xb40500000054152000,0xb80510000084242000,0xbc05200000d4332000,0xe40530000051542000,0xe80540000082532000,0xec0550000083522000,0xfc0560000084422000,0x1180570000055142000,0x11c0580000085232000,0x1200590000085322000,0x16c05a0000054512000,0x17405c0000055412000,0x14c05e0000081551000,0x13405f0000052451000,0x1380600000093351000,0x1500610000052541000,0x13c0620000083441000,0x1540630000093531000,0x1440640000054251000,0x1480650000084341000,0x1580660000084431000,0x15c0670000085151000,0x1600680000055241000,0x1640690000095331000,0x16806a0000054521000,0x17006b0000055421000,0x1b406c0000085511000,0x1b80010000051146000,0x1bc0030000041236000,0x1c00050000042136000,0x1c40070000041326000,0x1c800900000d2226000,0x1cc00b0000043126000,0x1d001d0000051416000,0x1d401e0000042316000,0x1d801f0000043216000,0x1dc0290000054116000,0x780000051164000,0x300790000041263000,0x3407a0000042163000,0x5407b0000041362000,0x5807c00000d2262000,0x5c07d0000043162000,0x12807e0000051461000,0x12c07f0000042361000,0x1300800000043261000,0x1400810000054161000,0x20c0820000051614000,0x2080840000041623000,0x2180850000042613000,0x2100870000041632000,0x21408800000d2622000,0x2280890000043612000,0x21c08b0000051641000,0x22008c0000042631000,0x22408d0000043621000,0x23c08e0000054611000,0x2440900000056114000,0x2400920000046123000,0x2500930000046213000,0x2480950000046132000,0x24c09600000d6222000,0x2600970000046312000,0x2540990000056141000,0x25809a0000046231000,0x25c09b0000046321000,0x27409c0000056411000,0x27806e0000001137000,0x27c06f0000001227000,0x2800700000002127000,0x2840710000001317000,0x2880720000002217000,0x28c0730000003117000,0x1e00a40000001173000,0x1e40a50000001272000,0x1e80a60000002172000,0x1ec0a70000001371000,0x1f00a80000002271000,0x1f40a90000003171000,0x2ac0aa0000001713000,0x2a80ac0000001722000,0x2b80ad0000002712000,0x2b00af0000001731000,0x2b40b00000002721000,0x2c80b10000003711000,0x2d00b30000007113000,0x2cc0b50000007122000,0x2dc0b60000007212000,0x2d40b80000007131000,0x2d80b90000007221000,0x2ec0ba0000007311000]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests30 : v30.toList.all (rowOK e31 (3:Fin 7) 4 v31)=true := by decide +kernel
theorem good30 : Valid e30 v30 := next _ _ _ _ _ good31 tests30
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e29 : List (Edge 7) := (2,6)::e30
private def p29_0 : List ℕ := [0x82155000,0x40000000052245000,0x80000000053145000,0x20000042145100,0xc0000000092335000,0x100000000083235000,0x40000092235100,0x50000083135100,0x2135200,0x180000000052254000,0x1c0000000053154000,0x70000042154100,0x200000000082344000,0x240000000083244000,0x90000092244100,0xa0000093144100,0x2144200,0x2c00000000d3334000,0xb00000c2334100,0xc00000c3234100,0x2234200,0x3134200,0x2134300,0x340000000092353000,0x380000000083253000,0xe0000092253100,0xf0000083153100,0x2153200]
private def p29_1 : List ℕ := [0x4000000000d3343000,0x1000000c2343100,0x1100000c3243100,0x2243200,0x3143200,0x2143300,0x120000313333100,0x2333200,0x3233200,0x2233300,0x3133300,0x2133400,0x4c0000000052425000,0x500000000083325000,0x140000092325100,0x150000093225100,0x2225200,0x580000000082434000,0x5c0000000083424000,0x170000092424100,0x1800000c3324100,0x2324200,0x3224200,0x2224300,0x640000000082443000,0x6800000000d3433000,0x1a00000c2433100,0x1b00000c3423100]
private def p29_2 : List ℕ := [0x2423200,0x3323200,0x2323300,0x3223300,0x2223400,0x140000000094135000,0x540000000084225000,0x1c0000044125100,0x3125200,0x280000000084144000,0x3000000000d4234000,0x1d0000094134100,0x6000000000d4324000,0x1e0000094224100,0x4124200,0x3124300,0x4400000000d4243000,0x1f0000094143100,0x480000000304333000,0x2000000c4233100,0x4133200,0x2100000c4323100,0x4223200,0x4123300,0x3123400,0x880000000082515000,0x8c0000000053415000,0x230000042415100]
private def p29_3 : List ℕ := [0x240000083315100,0x2315200,0x940000000052524000,0x980000000053514000,0x260000042514100,0x270000093414100,0x2414200,0x3314200,0x2314300,0xa00000000092533000,0xa40000000083523000,0x290000092523100,0x2a0000083513100,0x2513200,0x3413200,0x2413300,0x3313300,0x2313400,0x900000000094315000,0x2b0000044215100,0x3215200,0x9c0000000084414000,0x2c0000094314100,0x4214200,0x3214300,0x6c00000000d4423000,0x2d0000094413100,0x4313200]
private def p29_4 : List ℕ := [0x4213300,0x3213400,0x700000000055125000,0xac0000000055215000,0x2e0000095115100,0x4115200,0x740000000085134000,0x780000000085224000,0x2f0000045124100,0xb00000000085314000,0x300000045214100,0x5114200,0x4114300,0x8000000000d5233000,0x310000085133100,0x8400000000d5323000,0x320000095223100,0x5123200,0x330000085313100,0x5213200,0x5113300,0x4113400,0xd00000000052452000,0xd40000000083352000,0x350000092352100,0x360000093252100,0x2252200,0xdc0000000083442000]
private def p29_5 : List ℕ := [0x370000092442100,0x3800000c3342100,0x2342200,0x3242200,0x2242300,0x3900000c3432100,0x2432200,0x3332200,0x2332300,0x3232300,0x2232400,0x3c0000000094153000,0xd80000000084252000,0x3a0000044152100,0x3152200,0xe000000000d4342000,0x3b0000094242100,0x4142200,0x3142300,0x3c00000c4332100,0x4232200,0x4132300,0x3132400,0xf40000000052542000,0xf80000000083532000,0x3e0000092532100,0x3f0000093522100,0x2522200]
private def p29_6 : List ℕ := [0x3422200,0x2422300,0x3322300,0x2322400,0xe400000000d4432000,0x400000094422100,0x4322200,0x4222300,0x3222400,0x7c0000000085143000,0xec0000000085242000,0x410000045142100,0xf000000000d5332000,0x420000095232100,0x5132200,0x430000095322100,0x5222200,0x5122300,0x4122400,0xa80000000094513000,0xfc0000000084522000,0x440000044512100,0x3512200,0x4412200,0x3412300,0x4312300,0x3312400,0xb40000000085413000]
private def p29_7 : List ℕ := [0x1000000000085422000,0x450000045412100,0x5312200,0x5212300,0x4212400,0x1180000000082551000,0x11c0000000053451000,0x470000042451100,0x480000083351100,0x2351200,0x1240000000053541000,0x490000042541100,0x4a0000093441100,0x2441200,0x3341200,0x2341300,0x4b0000083531100,0x2531200,0x3431200,0x2431300,0x3331300,0x2331400,0x1200000000094351000,0x4c0000044251100,0x3251200,0x1280000000084441000,0x4d0000094341100,0x4241200]
private def p29_8 : List ℕ := [0x3241300,0x4e0000094431100,0x4331200,0x4231300,0x3231400,0xe80000000055152000,0x1300000000055251000,0x4f0000095151100,0x4151200,0x1340000000085341000,0x500000045241100,0x5141200,0x4141300,0x510000085331100,0x5231200,0x5131300,0x4131400,0x12c0000000094531000,0x520000044521100,0x3521200,0x4421200,0x3421300,0x4321300,0x3321400,0x1380000000085431000,0x530000045421100,0x5321200,0x5221300]
private def p29_9 : List ℕ := [0x4221400,0x1100000000055512000,0x1480000000055521000,0x540000095511100,0x4511200,0x5411200,0x4411300,0x5311300,0x4311400,0x2125300,0x2124400,0x2123500,0x2215300,0x2214400,0x2213500,0x3115300,0x3114400,0x3113500,0x2152300,0x2142400,0x2132500,0x2222500,0x3122500,0x2512300,0x2412400,0x2312500,0x3212500,0x5112400]
private def p29_10 : List ℕ := [0x4112500,0x2251300,0x2241400,0x2231500,0x3151300,0x3141400,0x3131500,0x2521300,0x2421400,0x2321500,0x3221500,0x5121400,0x4121500,0x3511300,0x3411400,0x3311500,0x5211400,0x4211500,0x1540000000052146000,0x1580000000042236000,0x15c0000000043136000,0x570000052136100,0x1600000000042326000,0x16400000000d3226000,0x5900000c2226100,0x5a0000053126100,0x2126200,0x16c0000000052416000]
private def p29_11 : List ℕ := [0x1700000000043316000,0x5c0000052316100,0x5d0000053216100,0x2216200,0x1680000000044126000,0x1740000000044216000,0x5e0000044116100,0x3116200,0x1780000000055116000,0x17c0000000052164000,0x1800000000042263000,0x1840000000043163000,0x610000052163100,0x1880000000042362000,0x18c00000000d3262000,0x6300000c2262100,0x640000053162100,0x2162200,0x1940000000052461000,0x1980000000043361000,0x660000052361100,0x670000053261100,0x2261200,0x1900000000044162000,0x19c0000000044261000,0x680000044161100,0x3161200,0x1a00000000055161000]
private def p29_12 : List ℕ := [0x1a40000000052614000,0x1a80000000042623000,0x1ac0000000043613000,0x6b0000052613100,0x1b00000000042632000,0x1b400000000d3622000,0x6d00000c2622100,0x6e0000053612100,0x2612200,0x1bc0000000052641000,0x1c00000000043631000,0x700000052631100,0x710000053621100,0x2621200,0x1b80000000044612000,0x1c40000000044621000,0x720000044611100,0x3611200,0x1c80000000055611000,0xbc0000000056124000,0xc00000000056214000,0x730000046114100,0xc40000000096133000,0xc80000000086223000,0x740000056123100,0xcc0000000096313000,0x750000056213100,0x6113200]
private def p29_13 : List ℕ := [0x1080000000086232000,0x760000056132100,0x10c0000000086322000,0x7700000c6222100,0x6122200,0x780000056312100,0x6212200,0x6112300,0x1040000000056142000,0x1400000000056241000,0x790000046141100,0x1440000000096331000,0x7a0000056231100,0x6131200,0x7b0000056321100,0x6221200,0x6121300,0x1140000000056412000,0x14c0000000056421000,0x7c0000046411100,0x6311200,0x6211300,0xb80000000086115000,0x13c0000000086151000,0x1500000000086511000,0x2115400,0x2114500,0x2113600]
private def p29_14 : List ℕ := [0x2122600,0x2212600,0x3112600,0x2151400,0x2141500,0x2131600,0x2221600,0x3121600,0x2511400,0x2411500,0x2311600,0x3211600,0x5111500,0x4111600,0x2116300,0x2161300,0x2611300,0x6111400,0x1f40000000002137000,0x1f80000000002227000,0x1fc0000000003127000,0x7f0000002127100,0x2000000000002317000,0x2040000000003217000,0x810000002217100,0x820000003117100,0x2117200,0x2080000000004117000]
private def p29_15 : List ℕ := [0x20c0000000002173000,0x2100000000002272000,0x2140000000003172000,0x850000002172100,0x2180000000002371000,0x21c0000000003271000,0x870000002271100,0x880000003171100,0x2171200,0x2200000000004171000,0x2240000000002713000,0x2280000000002722000,0x22c0000000003712000,0x8b0000002712100,0x2300000000002731000,0x2340000000003721000,0x8d0000002721100,0x8e0000003711100,0x2711200,0x2380000000004711000,0x1d00000000047123000,0x1d40000000047213000,0x8f0000007113100,0x1d80000000047132000,0x1dc00000000d7222000,0x900000007122100,0x1e00000000047312000,0x910000007212100]
private def p29_16 : List ℕ := [0x7112200,0x1e80000000047231000,0x920000007131100,0x1ec0000000047321000,0x930000007221100,0x7121200,0x940000007311100,0x7211200,0x7111300,0x1cc0000000057114000,0x1e40000000057141000,0x1f00000000057411000]
def v29 : Array Cell := ((p29_0++p29_1++p29_2++p29_3++p29_4++p29_5++p29_6++p29_7++p29_8++p29_9++p29_10++p29_11++p29_12++p29_13++p29_14++p29_15++p29_16).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_0 : p29_0.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_1 : p29_1.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_2 : p29_2.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_3 : p29_3.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_4 : p29_4.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_5 : p29_5.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_6 : p29_6.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_7 : p29_7.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_8 : p29_8.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_9 : p29_9.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_10 : p29_10.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_11 : p29_11.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_12 : p29_12.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_13 : p29_13.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_14 : p29_14.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_15 : p29_15.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert29_16 : p29_16.all (fun z=> rowOK e30 (2:Fin 7) 6 v30 (readCell z))=true := by decide +kernel
private theorem tests29 : v29.toList.all (rowOK e30 (2:Fin 7) 6 v30)=true := by
  simp only [v29,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert29_0,cert29_1,cert29_2,cert29_3,cert29_4,cert29_5,cert29_6,cert29_7,cert29_8,cert29_9,cert29_10,cert29_11,cert29_12,cert29_13,cert29_14,cert29_15,cert29_16,Bool.and_self]
theorem good29 : Valid e29 v29 := next _ _ _ _ _ good30 tests29
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e28 : List (Edge 7) := (2,6)::e29
private def p28_0 : List ℕ := [0x83155000,0x40000000053245000,0xc0020000083145100,0x100000000093335000,0x180050000113235100,0x200070000093135200,0x240000000053254000,0x2c00a0000083154100,0x300000000083344000,0x3800d0000113244100,0x4000f0000083144200,0x480110000183334100,0x5001300000d3234200,0x580150000003134300,0x5c0000000093353000,0x640180000113253100,0x6c01a0000093153200,0x7401c0000183343100,0x7c01e00000d3243200,0x840200000003143300,0x8c0220000303333200,0x940240000003233300,0x9c0260000003133400,0xa00000000053425000,0xa80290000113325100,0xb002b0000083225200,0xb40000000083434000,0xbc02e0000113424100]
private def p28_1 : List ℕ := [0xc403000000d3324200,0xcc0320000003224300,0xd00000000083443000,0xd80350000183433100,0xe003700000d3423200,0xe80390000003323300,0xf003b0000003223400,0x80000000054145000,0x140000000084235000,0x1c03d0000104135100,0xa40000000084325000,0xac03e0000114225100,0x10003f0000054125200,0x340000000084244000,0x3c0410000114144100,0x4400000000d4334000,0x4c0420000184234100,0x540430000084134200,0xc00440000184324100,0xc80450000084224200,0x11c0460000004124300,0x7000000000d4343000,0x780480000184243100,0x800490000084143200,0x8804a0000614333100,0x9004b00000d4233200,0x9804c0000004133300,0xe404d00000d4323200]
private def p28_2 : List ℕ := [0xec04e0000004223300,0x14004f0000004123400,0x1440000000083515000,0x14c0520000083415100,0x1540540000093315200,0x1580000000053524000,0x1600570000083514100,0x1680590000083414200,0x17005b0000003314300,0x1740000000093533000,0x17c05e0000113523100,0x1840600000093513200,0x18c0620000003413300,0x1940640000003313400,0x1480000000054415000,0x1500660000104315100,0x1a00670000054215200,0xb80000000084424000,0x1640690000114414100,0x16c06a0000084314200,0x1b006b0000004214300,0xd400000000d4433000,0xdc06d0000184423100,0x18806e0000084413200,0x19006f0000004313300,0x1c40700000004213400,0xf40000000095135000,0xf80000000085225000]
private def p28_3 : List ℕ := [0xfc0720000085125100,0x1980000000095315000,0x19c0730000085215100,0x1d40740000085115200,0x10800000000d5234000,0x10c0760000115134100,0x11000000000d5324000,0x1140770000115224100,0x1180780000055124200,0x1a80790000115314100,0x1ac07a0000055214200,0x1f007b0000005114300,0x1280000000305333000,0x12c07d0000185233100,0x13007e0000095133200,0x13407f0000185323100,0x1380800000085223200,0x13c0810000005123300,0x1bc0820000095313200,0x1c00830000005213300,0x2140840000005113400,0x2180000000053452000,0x2200870000113352100,0x2280890000083252200,0x23008b0000113442100,0x23808d00000d3342200,0x24008f0000003242300,0x24809100000d3432200]
private def p28_4 : List ℕ := [0x2500930000003332300,0x2580950000003232400,0x280000000054154000,0x600000000084253000,0x680970000104153100,0x21c0000000084352000,0x2240980000114252100,0x2680990000054152200,0x23409b0000184342100,0x23c09c0000084242200,0x27809d0000004142300,0x24c09f00000d4332200,0x2540a00000004232300,0x2880a10000004132400,0x28c0000000053542000,0x2940a40000113532100,0x29c0a60000083522200,0x2a40a80000003422300,0x2ac0aa0000003322400,0x22c0000000084442000,0x2440ac0000184432100,0x2a00ad0000084422200,0x2a80ae0000004322300,0x2c00af0000004222400,0x1040000000085144000,0x12000000000d5243000,0x1240b10000115143100,0x26c00000000d5342000]
private def p28_5 : List ℕ := [0x2700b20000115242100,0x2740b30000055142200,0x27c0b40000185332100,0x2800b50000085232200,0x2840b60000005132300,0x2b80b70000085322200,0x2bc0b80000005222300,0x2e80b90000005122400,0x15c0000000054514000,0x1780000000084523000,0x1800bb0000104513100,0x2900000000084532000,0x2980bc0000114522100,0x2f80bd0000054512200,0x3000bf0000004412300,0x3080c10000004312400,0x1a40000000085414000,0x1b400000000d5423000,0x1b80c30000115413100,0x2b000000000d5432000,0x2b40c40000115422100,0x2fc0c50000055412200,0x3040c60000005312300,0x3200c70000005212400,0x3240000000083551000,0x32c0ca0000083451100,0x3340cc0000093351200,0x33c0ce0000083541100]
private def p28_6 : List ℕ := [0x3440d00000083441200,0x34c0d20000003341300,0x3540d40000093531200,0x35c0d60000003431300,0x3640d80000003331400,0x3280000000054451000,0x3300da0000104351100,0x3700db0000054251200,0x3400dd0000114441100,0x3480de0000084341200,0x3800df0000004241300,0x3580e10000084431200,0x3600e20000004331300,0x3900e30000004231400,0x25c0000000095153000,0x2600000000085252000,0x2640e50000085152100,0x3680000000095351000,0x36c0e60000085251100,0x3a00e70000085151200,0x3780e90000115341100,0x37c0ea0000055241200,0x3b00eb0000005141300,0x3880ed0000095331200,0x38c0ee0000005231300,0x3c00ef0000005131400,0x3380000000054541000,0x3500f10000104531100]
private def p28_7 : List ℕ := [0x3cc0f20000054521200,0x3d40f40000004421300,0x3dc0f60000004321400,0x3740000000085441000,0x3840f80000115431100,0x3d00f90000055421200,0x3d80fa0000005321300,0x3f00fb0000005221400,0x2ec0000000095513000,0x2f00000000085522000,0x2f40fd0000085512100,0x3c40000000095531000,0x3c80fe0000085521100,0x4000ff0000085511200,0x4081010000005411300,0x4101030000005311400,0x4140400000003125300,0x4180470000003124400,0x41c0500000003123500,0x4200680000003215300,0x42406c0000003214400,0x4280710000003213500,0x42c0750000004115300,0x43007c0000004114400,0x4340850000004113500,0x43809a0000003152300,0x43c09e0000003142400,0x4400a20000003132500]
private def p28_8 : List ℕ := [0x4440b00000003222500,0x4480ba0000004122500,0x44c0be0000003512300,0x4500c00000003412400,0x4540c20000003312500,0x4580c80000004212500,0x4601170000005112500,0x4640dc0000003251300,0x4680e00000003241400,0x46c0e40000003231500,0x4700e80000004151300,0x4740ec0000004141400,0x4780f00000004131500,0x47c0f30000003521300,0x4800f50000003421400,0x4840f70000003321500,0x4880fc0000004221500,0x4901230000005121500,0x4941000000004511300,0x4981020000004411400,0x49c1040000004311500,0x4a41280000005211500,0x4a80000000053146000,0x4ac0000000043236000,0x4b412c0000093136100,0x4b80000000043326000,0x4c012f0000183226100,0x4c81310000043126200]
private def p28_9 : List ℕ := [0x4cc0000000053416000,0x4d41340000093316100,0x4dc1360000043216200,0x4b00000000044136000,0x4bc00000000d4226000,0x4c41380000094126100,0x4d00000000044316000,0x4d81390000094216100,0x4ec13a0000054116200,0x4e00000000045126000,0x4e40000000045216000,0x4e813c0000085116100,0x4f40000000053164000,0x4f80000000043263000,0x50013f0000093163100,0x5040000000043362000,0x50c1420000183262100,0x5141440000043162200,0x5180000000053461000,0x5201470000093361100,0x5281490000043261200,0x4fc0000000044163000,0x50800000000d4262000,0x51014b0000094162100,0x51c0000000044361000,0x52414c0000094261100,0x53814d0000054161200,0x52c0000000045162000]
private def p28_10 : List ℕ := [0x5300000000045261000,0x53414f0000085161100,0x5400000000053614000,0x5440000000043623000,0x54c1520000093613100,0x5500000000043632000,0x5581550000183622100,0x5601570000043612200,0x5640000000053641000,0x56c15a0000093631100,0x57415c0000043621200,0x5480000000044613000,0x55400000000d4622000,0x55c15e0000094612100,0x5680000000044631000,0x57015f0000094621100,0x5841600000054611200,0x5780000000045612000,0x57c0000000045621000,0x5801620000085611100,0x1d80000000086134000,0x1dc0000000086224000,0x1e01630000086124100,0x1e40000000086314000,0x1e81640000086214100,0x1ec1650000056114200,0x1f400000000d6233000,0x1f81660000106133100]
private def p28_11 : List ℕ := [0x1fc00000000d6323000,0x2001670000116223100,0x2041680000046123200,0x2081690000106313100,0x20c16a0000046213200,0x21016b0000006113300,0x2d000000000d6332000,0x2d416c0000116232100,0x2d816d0000046132200,0x2dc16e0000116322100,0x2e016f00000d6222200,0x2e41700000006122300,0x3181710000046312200,0x31c1720000006212300,0x45c1730000006112400,0x2c40000000086143000,0x2c80000000086242000,0x2cc1740000086142100,0x3a40000000086341000,0x3a81750000086241100,0x3ac1760000056141200,0x3b41770000106331100,0x3b81780000046231200,0x3bc1790000006131300,0x3e817a0000046321200,0x3ec17b0000006221300,0x48c17c0000006121400,0x30c0000000086413000]
private def p28_12 : List ℕ := [0x3100000000086422000,0x31417d0000086412100,0x3e00000000086431000,0x3e417e0000086421100,0x40417f0000056411200,0x40c1800000006311300,0x4a01810000006211400,0x1c80000000056125000,0x1cc0000000056215000,0x1d01820000116115100,0x3940000000056152000,0x3980000000056251000,0x39c1830000116151100,0x3f40000000056512000,0x3f80000000056521000,0x3fc1840000116511100,0x61410b0000003115400,0x61810c0000003114500,0x61c10d0000003113600,0x6201120000003122600,0x6241160000003212600,0x6281180000004112600,0x62c11c0000003151400,0x63011d0000003141500,0x63411e0000003131600,0x6381220000003221600,0x63c1240000004121600,0x6401250000003511400]
private def p28_13 : List ℕ := [0x6441260000003411500,0x6481270000003311600,0x64c1290000004211600,0x6541940000005111600,0x65813b0000003116300,0x65c14e0000003161300,0x6601610000003611300,0x6501990000006111500,0x6680000000003137000,0x66c0000000003227000,0x67419c0000003127100,0x6780000000003317000,0x68019f0000003217100,0x6881a10000003117200,0x6700000000004127000,0x67c0000000004217000,0x6841a30000004117100,0x68c0000000005117000,0x4f00000000056116000,0x6900000000003173000,0x6940000000003272000,0x69c1a60000003172100,0x6a00000000003371000,0x6a81a90000003271100,0x6b01ab0000003171200,0x6980000000004172000,0x6a40000000004271000,0x6ac1ad0000004171100]
private def p28_14 : List ℕ := [0x6b40000000005171000,0x53c0000000056161000,0x6b80000000003713000,0x6bc0000000003722000,0x6c41b00000003712100,0x6c80000000003731000,0x6d01b30000003721100,0x6d81b50000003711200,0x6c00000000004712000,0x6cc0000000004721000,0x6d41b70000004711100,0x6dc0000000005711000,0x5880000000056611000,0x5980000000097133000,0x59c0000000087223000,0x5a01b80000097123100,0x5a40000000097313000,0x5a81b90000097213100,0x5ac1ba0000007113200,0x5b00000000087232000,0x5b41bb0000097132100,0x5b80000000087322000,0x5bc1bc0000187222100,0x5c01bd0000007122200,0x5c41be0000097312100,0x5c81bf0000007212200,0x5cc1c00000007112300,0x5dc0000000097331000]
private def p28_15 : List ℕ := [0x5e01c10000097231100,0x5e41c20000007131200,0x5e81c30000097321100,0x5ec1c40000007221200,0x5f01c50000007121300,0x6001c60000007311200,0x6041c70000007211300,0x6641c80000007111400,0x58c0000000057124000,0x5900000000057214000,0x5941c90000087114100,0x5d00000000057142000,0x5d40000000057241000,0x5d81ca0000087141100,0x5f40000000057412000,0x5f80000000057421000,0x5fc1cb0000087411100,0x6080000000087115000,0x60c0000000087151000,0x6100000000087511000]
def v28 : Array Cell := ((p28_0++p28_1++p28_2++p28_3++p28_4++p28_5++p28_6++p28_7++p28_8++p28_9++p28_10++p28_11++p28_12++p28_13++p28_14++p28_15).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_0 : p28_0.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_1 : p28_1.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_2 : p28_2.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_3 : p28_3.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_4 : p28_4.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_5 : p28_5.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_6 : p28_6.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_7 : p28_7.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_8 : p28_8.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_9 : p28_9.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_10 : p28_10.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_11 : p28_11.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_12 : p28_12.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_13 : p28_13.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_14 : p28_14.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert28_15 : p28_15.all (fun z=> rowOK e29 (2:Fin 7) 6 v29 (readCell z))=true := by decide +kernel
private theorem tests28 : v28.toList.all (rowOK e29 (2:Fin 7) 6 v29)=true := by
  simp only [v28,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert28_0,cert28_1,cert28_2,cert28_3,cert28_4,cert28_5,cert28_6,cert28_7,cert28_8,cert28_9,cert28_10,cert28_11,cert28_12,cert28_13,cert28_14,cert28_15,Bool.and_self]
theorem good28 : Valid e28 v28 := next _ _ _ _ _ good29 tests28
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e27 : List (Edge 7) := (2,5)::e28
private def p27_0 : List ℕ := [0x83255000,0x40000000053345000,0x800100000c3245100,0x100030000093335100,0x140040000083235200,0x180000000053354000,0x1c00600000c3254100,0x240080000193344100,0x280090000183244200,0x3000b0000253334200,0x3400c00000c3234300,0x3c00e0000093353100,0x4000f0000083253200,0x480110000253343200,0x4c01200000c3243300,0x540140000313333300,0x580150000003233400,0xc0000000093435000,0x6001700000d3425100,0x640180000183325200,0x200000000083444000,0x2c01a0000103434100,0x7001b0000043424200,0x7401c00000c3324300,0x4401e0000103443100,0x5001f0000183433200,0x8402000000c3423300,0x880210000003323400]
private def p27_1 : List ℕ := [0x8c0000000054245000,0x900000000084335000,0x940240000084235100,0x9c0260000194325100,0xa002700000c4225200,0xa40000000084344000,0xa80290000194244100,0xb002b0000244334100,0xb402c0000114234200,0xbc02e0000114324200,0xc002f0000094224300,0xc80310000244343100,0xcc0320000114243200,0xd40340000544333200,0xd803500000c4233300,0xe003700000c4323300,0xe40380000004223400,0x5c0000000053525000,0xec03a0000003515100,0xf003b0000113415200,0x680000000083534000,0x6c03d00000d3524100,0xfc03e0000003514200,0x10003f0000093414300,0x7c0410000203533100,0x800420000043523200,0x1100430000083513300,0x1140440000003413400]
private def p27_2 : List ℕ := [0x980000000084425000,0x11c0460000144415100,0x1200470000154315200,0xac00000000d4434000,0xb80490000104424100,0x12c04a0000184414200,0x13004b0000094314300,0xd004d0000554433100,0xdc04e0000254423200,0x14004f0000094413300,0x1440500000004313400,0x1480000000095235000,0x14c0000000085325000,0x1500530000005225100,0x1580550000105315100,0x15c0560000005215200,0x16000000000d5334000,0x1640580000055234100,0x16c05a0000055324100,0x17005b00000c5224200,0x17805d00000c5314200,0x17c05e0000045214300,0x1840600000195333100,0x1880610000215233200,0x1900630000115323200,0x1940640000095223300,0x19c0660000085313300,0x1a00670000005213400]
private def p27_3 : List ℕ := [0x380000000093453000,0x1a806900000d3452100,0x1ac06a0000183352200,0x1b406c0000043442200,0x1b806d00000c3342300,0x1c006f00000c3432300,0x1c40700000003332400,0x1c80000000054254000,0x1cc0000000084353000,0x1d00730000084253100,0x1d80750000194352100,0x1dc07600000c4252200,0x1e40780000114342200,0x1e80790000094242300,0x1f007b00000c4332300,0x1f407c0000004232400,0x780000000083543000,0x1b007e00000d3542100,0x1bc07f0000043532200,0x2040800000093522300,0x2080810000003422400,0xc400000000d4443000,0x1e00830000104442100,0x1ec0840000254432200,0x2180850000094422300,0x21c0860000004322400,0x2200000000085244000,0x22400000000d5343000]
private def p27_4 : List ℕ := [0x2280890000055243100,0x23008b0000055342100,0x23408c00000c5242200,0x23c08e0000115332200,0x24008f0000095232300,0x2480910000095322300,0x24c0920000005222400,0x1240000000084524000,0x12809400000d4514100,0x13400000000d4533000,0x1380950000104523100,0x13c0960000094513200,0x2100970000104532100,0x2140980000184522200,0x2680990000044512300,0x26c09a0000004412400,0x16800000000d5424000,0x17409c0000195414100,0x1800000000305433000,0x18c09d0000245423100,0x19809e0000085413200,0x23809f0000245432100,0x2440a00000185422200,0x2880a10000045412300,0x28c0a20000005312400,0x1a40000000053552000,0x2940a40000003551100,0x2980a50000113451200]
private def p27_5 : List ℕ := [0x2a00a70000003541200,0x2a40a80000093441300,0x2ac0aa0000083531300,0x2b00ab0000003431400,0x1d40000000084452000,0x2b80ad0000144451100,0x2bc0ae0000154351200,0x2c40b00000184441200,0x2c80b10000094341300,0x2d00b30000094431300,0x2d40b40000004331400,0x2d80000000095253000,0x2dc0000000085352000,0x2e00b70000005252100,0x2e80b90000105351100,0x2ec0ba0000005251200,0x2f40bc00000c5341200,0x2f80bd0000045241300,0x3000bf0000085331300,0x3040c00000005231400,0x20c0000000084542000,0x2c00c200000d4541100,0x2cc0c30000094531200,0x3140c40000044521300,0x3180c50000004421400,0x22c00000000d5442000,0x2f00c70000195441100,0x2fc0c80000085431200]
private def p27_6 : List ℕ := [0x3280c90000045421300,0x32c0ca0000005321400,0x27400000000d5523000,0x2780cc0000095513100,0x27c00000000d5532000,0x2800cd0000195522100,0x2840ce00000d5512200,0x3200cf0000095531100,0x3240d000000d5521200,0x3480d10000095511300,0x34c0d20000005411400,0x1180000000054515000,0x1540000000095415000,0x2700000000085514000,0x2b40000000054551000,0x2e40000000095451000,0x31c0000000085541000,0x3500190000093225300,0x35401d0000003224400,0x3580220000003223500,0x35c03c0000083315300,0x3600400000003314400,0x3640450000003313500,0x3680480000044215300,0x36c04c0000004214400,0x3700510000004213500,0x37406b0000093252300,0x37806e0000003242400]
private def p27_7 : List ℕ := [0x37c0710000003232500,0x3800820000003322500,0x3840870000004222500,0x38c0e20000003512400,0x3900e30000003412500,0x39409b0000004312500,0x3980a30000005212500,0x39c0a60000083351300,0x3a00a90000003341400,0x3a40ac0000003331500,0x3a80af0000044251300,0x3ac0b20000004241400,0x3b00b50000004231500,0x3b80ed0000003521400,0x3bc0ee0000003421500,0x3c00c60000004321500,0x3c40cb0000005221500,0x3cc0f20000004511400,0x3d00f30000004411500,0x3d40d30000005311500,0x3d80000000053246000,0x3dc0000000043336000,0x3e00f700000d3236100,0x3e80f90000143326100,0x3ec0fa0000153226200,0x3e40000000043426000,0x3f40fc0000053416100,0x3f80fd00000c3316200]
private def p27_8 : List ℕ := [0x3fc0000000044236000,0x40000000000d4326000,0x4041000000044226100,0x40c10200000d4316100,0x4101030000044216200,0x3f00000000053516000,0x4080000000044416000,0x4140000000045226000,0x4180000000045316000,0x41c1060000045216100,0x4200000000053264000,0x4240000000043363000,0x42810900000d3263100,0x43010b0000143362100,0x43410c0000153262200,0x42c0000000043462000,0x43c10e0000053461100,0x44010f00000c3361200,0x4440000000044263000,0x44800000000d4362000,0x44c1120000044262100,0x45411400000d4361100,0x4581150000044261200,0x4380000000053561000,0x4500000000044461000,0x45c0000000045262000,0x4600000000045361000,0x4641180000045261100]
private def p27_9 : List ℕ := [0xf40000000053624000,0xf811a00000c3614100,0x1040000000093633000,0x10811b0000153623100,0x10c11c0000003613200,0x1fc11d0000153632100,0x20011e0000113622200,0x38811f0000053612300,0x1f80000000053642000,0x29c12000000c3641100,0x2a81210000003631200,0x3b41220000053621300,0x2540000000084623000,0x25812300000c4613100,0x25c0000000084632000,0x2601240000054622100,0x2641250000044612200,0x30c12600000c4631100,0x3101270000044621200,0x3c81280000044611300,0xe80000000083615000,0x2500000000054614000,0x2900000000083651000,0x3080000000054641000,0x3300000000095613000,0x3340000000085622000,0x3381290000045612100,0x33c0000000095631000]
private def p27_10 : List ℕ := [0x34012a0000045621100,0x34412b0000005611200,0x4b00000000086234000,0x4b40000000086324000,0x4b812d0000006224100,0x4c012f0000006314100,0x4c413000000d6214200,0x4c800000000d6333000,0x4cc13200001c6233100,0x4d41340000056323100,0x4d81350000146223200,0x4e013700000d6313200,0x4e41380000056213300,0x4ec13a0000056332100,0x4f013b0000146232200,0x4f813d0000046322200,0x4fc13e00000c6222300,0x5041400000056312300,0x5081410000006212400,0x50c0000000086243000,0x5100000000086342000,0x5141440000006242100,0x51c1460000006341100,0x52014700000d6241200,0x52814900000d6331200,0x52c14a0000056231300,0x53414c0000056321300,0x53814d0000006221400]
private def p27_11 : List ℕ := [0x4d000000000d6423000,0x4dc14f0000086413100,0x4e800000000d6432000,0x4f41500000196422100,0x5001510000056412200,0x5241520000086431100,0x5301530000056421200,0x5541540000046411300,0x5581550000006311400,0x55c0000000056225000,0x5600000000056315000,0x56415800000d6215100,0x4bc0000000086414000,0x5680000000056252000,0x56c0000000056351000,0x57015b00000d6251100,0x5180000000086441000,0x53c0000000086513000,0x5400000000086522000,0x54415d00000c6512100,0x5480000000086531000,0x54c15e00000c6521100,0x55015f00000c6511200,0x5800d70000003215400,0x5840d80000003214500,0x5880d90000003213600,0x58c0e00000003222600,0x5900e40000003312600]
private def p27_12 : List ℕ := [0x5940e50000004212600,0x5980e70000003251400,0x59c0e80000003241500,0x5a00e90000003231600,0x5a40ef0000003321600,0x5a80f00000004221600,0x5b016b0000003511500,0x5b416c0000003411600,0x5b80f40000004311600,0x5bc0f50000005211600,0x5c00fe0000053216300,0x5c41100000053261300,0x5ac1720000003611400,0x5cc1560000006211500,0x5d00000000003237000,0x5d40000000003327000,0x5d81750000003227100,0x5e01770000003317100,0x5e41780000003217200,0x5dc0000000003417000,0x5e80000000004227000,0x5ec0000000004317000,0x5f017b0000004217100,0x5f40000000005217000,0x5f80000000056216000,0x5fc0000000003273000,0x6000000000003372000,0x6041800000003272100]
private def p27_13 : List ℕ := [0x60c1820000003371100,0x6101830000003271200,0x6080000000003471000,0x6140000000004272000,0x6180000000004371000,0x61c1860000004271100,0x6200000000005271000,0x6240000000056261000,0x46c0000000043723000,0x47018a0000093713100,0x4740000000043732000,0x47818b0000183722100,0x47c18c0000043712200,0x48418d0000093731100,0x48818e0000043721200,0x5c818f0000003711300,0x4680000000053714000,0x4800000000053741000,0x48c0000000044713000,0x49000000000d4722000,0x4941900000094712100,0x4980000000044731000,0x49c1910000094721100,0x4a01920000054711200,0x4a40000000045712000,0x4a80000000045721000,0x4ac1930000085711100,0x5740000000056612000]
private def p27_14 : List ℕ := [0x5780000000056621000,0x57c19400000d6611100,0x6540000000097233000,0x6580000000087323000,0x65c1960000117223100,0x6641980000007313100,0x6681990000087213200,0x66c0000000087332000,0x67019b0000117232100,0x67819d0000107322100,0x67c19e0000197222200,0x6841a00000087312200,0x6881a10000007212300,0x6901a30000007331100,0x6941a40000087231200,0x69c1a60000087321200,0x6a01a70000007221300,0x6a81a90000007311300,0x6ac1aa0000007211400,0x6b00000000057224000,0x6b40000000057314000,0x6b81ad00000c7214100,0x6bc0000000057242000,0x6c00000000057341000,0x6c41b000000c7241100,0x6600000000097413000,0x6740000000087422000,0x6801b20000057412100]
private def p27_15 : List ℕ := [0x68c0000000097431000,0x6981b30000057421100,0x6a41b40000097411200,0x6d40000000087215000,0x6d80000000087251000,0x6c80000000057512000,0x6cc0000000057521000,0x6d01b70000007511100]
def v27 : Array Cell := ((p27_0++p27_1++p27_2++p27_3++p27_4++p27_5++p27_6++p27_7++p27_8++p27_9++p27_10++p27_11++p27_12++p27_13++p27_14++p27_15).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_0 : p27_0.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_1 : p27_1.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_2 : p27_2.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_3 : p27_3.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_4 : p27_4.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_5 : p27_5.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_6 : p27_6.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_7 : p27_7.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_8 : p27_8.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_9 : p27_9.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_10 : p27_10.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_11 : p27_11.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_12 : p27_12.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_13 : p27_13.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_14 : p27_14.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert27_15 : p27_15.all (fun z=> rowOK e28 (2:Fin 7) 5 v28 (readCell z))=true := by decide +kernel
private theorem tests27 : v27.toList.all (rowOK e28 (2:Fin 7) 5 v28)=true := by
  simp only [v27,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert27_0,cert27_1,cert27_2,cert27_3,cert27_4,cert27_5,cert27_6,cert27_7,cert27_8,cert27_9,cert27_10,cert27_11,cert27_12,cert27_13,cert27_14,cert27_15,Bool.and_self]
theorem good27 : Valid e27 v27 := next _ _ _ _ _ good28 tests27
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e26 : List (Edge 7) := (2,5)::e27
private def p26_0 : List ℕ := [0x83355000,0x80010000103345100,0x100030000103335200,0x180050000103354100,0x200070000303344200,0x280090000303334300,0x3000b0000103353200,0x3800d0000303343300,0x4000f0000303333400,0x40000000053445000,0xc0110000003435100,0x4c0120000243425200,0x1c0140000213444100,0x240150000353434200,0x5c0160000083424300,0x340180000353443200,0x3c0190000493433300,0x6c01a00000d3423400,0x700000000054345000,0x7801d0000004335100,0x8001f0000244325200,0x880210000214344100,0x900230000354334200,0x980250000084324300,0xa00270000354343200,0xa80290000494333300,0xb002b00000d4323400,0x440000000093535000]
private def p26_1 : List ℕ := [0x4802d0000093525100,0xbc02e0000113515200,0x540300000083534100,0x580310000103524200,0xcc0320000093514300,0x640340000093533200,0x680350000083523300,0xdc0360000093513400,0x740000000084435000,0x7c0380000214425100,0xe80390000294415200,0x8c03b0000304434100,0x9403c0000214424200,0xf803d0000214414300,0xa403f0000a84433200,0xac0400000304423300,0x1080410000084413400,0x10c0000000095335000,0x1140440000095325100,0x11c0460000115315200,0x1240480000085334100,0x12c04a0000105324200,0x13404c0000095314300,0x13c04e0000095333200,0x1440500000085323300,0x14c0520000095313400,0x140000000053454000,0x2c0540000003453100]
private def p26_2 : List ℕ := [0x1580550000243452200,0x1600570000083442300,0x16805900000d3432400,0x16c0000000054354000,0x17405c0000004353100,0x17c05e0000244352200,0x1840600000084342300,0x18c06200000d4332400,0x500000000083544000,0x600640000083543100,0x15c0650000103542200,0x1640660000083532300,0x1a00670000083522400,0x840000000084444000,0x9c0690000304443100,0x18006a0000214442200,0x18806b0000304432300,0x1b406c0000084422400,0x1b80000000085344000,0x1c006f0000085343100,0x1c80710000105342200,0x1d00730000085332300,0x1d80750000085322400,0xec00000000d4534000,0xf00770000084524100,0xf40780000244514200,0xfc0790000494533100,0x10007a0000354523200]
private def p26_3 : List ℕ := [0x10407b0000004513300,0x1ac07c0000354532200,0x1b007d0000214522300,0x1fc07e0000054512400,0x12000000000d5434000,0x1280800000085424100,0x1300810000245414200,0x1380820000495433100,0x1400830000355423200,0x1480840000005413300,0x1cc0850000355432200,0x1d40860000215422300,0x2200870000055412400,0x1500000000093553000,0x1540890000093552100,0x22c08a0000113551200,0x23408c0000093541300,0x23c08e0000093531400,0x1700000000084453000,0x1780900000214452100,0x2480910000294451200,0x2500930000214441300,0x2580950000084431400,0x25c0000000095353000,0x2640980000095352100,0x26c09a0000115351200,0x27409c0000095341300,0x27c09e0000095331400]
private def p26_4 : List ℕ := [0x1a400000000d4543000,0x1a80a00000084542100,0x24c0a10000244541200,0x2540a20000004531300,0x2900a30000054521400,0x1bc00000000d5443000,0x1c40a50000085442100,0x2700a60000245441200,0x2780a70000005431300,0x2a40a80000055421400,0x2080000000305533000,0x20c0aa0000305523100,0x2100ab0000105513200,0x2140ac0000305532100,0x2180ad0000305522200,0x21c0ae0000105512300,0x29c0af0000105531200,0x2a00b00000105521300,0x2c80b10000085511400,0xe00000000084525000,0xe40b30000184515100,0x1100000000085425000,0x1180b40000185415100,0x20000000000d5524000,0x2040b50000215514100,0x2400000000084552000,0x2440b60000184551100,0x2600000000085452000]
private def p26_5 : List ℕ := [0x2680b70000185451100,0x29400000000d5542000,0x2980b80000215541100,0x2d00000000095515000,0x2dc0000000095551000,0x2e40130000213325300,0x2e801700000d3324400,0x2ec01b0000003323500,0x2f002f0000183415300,0x2f40330000083414400,0x2f80370000003413500,0x2fc03a0000184315300,0x30003e0000084314400,0x3040420000004313500,0x3080560000213352300,0x30c05800000d3342400,0x31005a0000003332500,0x3140680000003422500,0x31806d0000004322500,0x3200c70000003512500,0x32407f0000004412500,0x3280880000005312500,0x32c08b0000183451300,0x33008d0000083441400,0x33408f0000003431500,0x3380920000184351300,0x33c0940000084341400,0x3400960000004331500]
private def p26_6 : List ℕ := [0x3480d10000003521500,0x34c0a40000004421500,0x3500a90000005321500,0x3580d50000004511500,0x35c0b20000005411500,0x3600000000053346000,0x3680d90000113336100,0x3700db0000293326200,0x3640000000043436000,0x36c0dd0000103426100,0x37c0de0000103416200,0x3800000000044336000,0x3880e10000104326100,0x3900e30000104316200,0x3740000000043526000,0x3780e50000003516100,0x38400000000d4426000,0x38c0e60000114416100,0x39c0000000045326000,0x3a40e80000005316100,0x3980000000044516000,0x3a00000000045416000,0x3a80000000053364000,0x3b00eb0000113363100,0x3b80ed0000293362200,0x3ac0000000043463000,0x3b40ef0000103462100,0x3c40f00000103461200]
private def p26_7 : List ℕ := [0x3c80000000044363000,0x3d00f30000104362100,0x3d80f50000104361200,0x3bc0000000043562000,0x3c00f70000003561100,0x3cc00000000d4462000,0x3d40f80000114461100,0x3e40000000045362000,0x3ec0fa0000005361100,0x3e00000000044561000,0x3e80000000045461000,0xc00000000083634000,0xc40fc0000093624100,0xc80fd00000d3614200,0xd00fe0000283633100,0xd40ff0000183623200,0xd81000000083613300,0x1981010000183632200,0x19c1020000083622300,0x31c1030000043612400,0x1900000000083643000,0x1941040000093642100,0x23010500000d3641200,0x2381060000083631300,0x3441070000043621400,0x1e400000000d4633000,0x1e81080000084623100,0x1ec1090000154613200]
private def p26_8 : List ℕ := [0x1f010a0000084632100,0x1f410b00001c4622200,0x1f810c0000004612300,0x28810d0000154631200,0x28c10e0000004621300,0x35410f0000054611400,0xb40000000053625000,0xb81100000093615100,0x1dc0000000084624000,0x1e01110000094614100,0x2240000000053652000,0x2281120000093651100,0x2800000000084642000,0x2841130000094641100,0x2a800000000d5623000,0x2ac1140000005613100,0x2b000000000d5632000,0x2b41150000215622100,0x2b81160000115612200,0x2bc1170000005631100,0x2c01180000115621200,0x2c41190000095611300,0x2cc0000000054615000,0x2d40000000085614000,0x2d80000000054651000,0x2e00000000085641000,0x4680000000086334000,0x47011b0000096324100]
private def p26_9 : List ℕ := [0x47811d00000d6314200,0x48011f0000286333100,0x4881210000186323200,0x4901230000086313300,0x4981250000186332200,0x4a01270000086322300,0x4a81290000046312400,0x4ac0000000086343000,0x4b412c0000096342100,0x4bc12e00000d6341200,0x4c41300000086331300,0x4cc1320000046321400,0x47c00000000d6433000,0x4841340000086423100,0x48c1350000156413200,0x4941360000086432100,0x49c13700001c6422200,0x4a41380000006412300,0x4c01390000156431200,0x4c813a0000006421300,0x4f013b0000056411400,0x4f40000000056325000,0x4fc13e0000096315100,0x46c0000000086424000,0x4741400000096414100,0x5040000000056352000,0x50c1420000096351100,0x4b00000000086442000]
private def p26_10 : List ℕ := [0x4b81440000096441100,0x4d000000000d6523000,0x4d41450000006513100,0x4d800000000d6532000,0x4dc1460000216522100,0x4e01470000116512200,0x4e41480000006531100,0x4e81490000116521200,0x4ec14a0000096511300,0x4f80000000056415000,0x5000000000086514000,0x5080000000056451000,0x5100000000086541000,0x52c0bc0000093315400,0x5300bd0000003314500,0x5340be0000003313600,0x5380c50000003322600,0x53c0c80000003412600,0x5400c90000004312600,0x5440cb0000093351400,0x5480cc0000003341500,0x54c0cd0000003331600,0x5500d20000003421600,0x5540d30000004321600,0x55c1560000003511600,0x5600d60000004411600,0x5640d70000005311600,0x5680df0000113316300]
private def p26_11 : List ℕ := [0x56c0f10000113361300,0x55815c0000003611500,0x57413c0000006311500,0x5780000000003337000,0x58015f0000003327100,0x5881610000003317200,0x57c0000000003427000,0x5841630000003417100,0x5900000000004327000,0x5981650000004317100,0x58c0000000003517000,0x5940000000004417000,0x59c0000000005317000,0x3940000000053616000,0x5a00000000056316000,0x5a40000000003373000,0x5ac16a0000003372100,0x5b416c0000003371200,0x5a80000000003472000,0x5b016e0000003471100,0x5bc0000000004372000,0x5c41700000004371100,0x5b80000000003571000,0x5c00000000004471000,0x5c80000000005371000,0x3dc0000000053661000,0x5cc0000000056361000,0x3f80000000093733000]
private def p26_12 : List ℕ := [0x3fc1740000193723100,0x4001750000083713200,0x4041760000193732100,0x4081770000293722200,0x40c1780000093712300,0x4181790000083731200,0x41c17a0000093721300,0x57017b0000003711400,0x3f00000000053724000,0x3f417c0000103714100,0x4100000000053742000,0x41417d0000103741100,0x4200000000084723000,0x42417e0000084713100,0x4280000000084732000,0x42c17f0000084722100,0x43018000000c4712200,0x4341810000084731100,0x43818200000c4721200,0x43c1830000084711300,0x4400000000083715000,0x4440000000054714000,0x4480000000083751000,0x44c0000000054741000,0x4500000000095713000,0x4540000000085722000,0x4581840000005712100,0x45c0000000095731000]
private def p26_13 : List ℕ := [0x4601850000005721100,0x4641860000095711200,0x5140000000086613000,0x5180000000086622000,0x51c1870000106612100,0x5200000000086631000,0x5241880000106621100,0x5281890000186611200,0x6280000000097333000,0x63018b0000197323100,0x63818d0000087313200,0x64018f0000197332100,0x6481910000297322200,0x6501930000097312300,0x6581950000087331200,0x6601970000097321300,0x6681990000007311400,0x66c0000000057324000,0x67419c0000107314100,0x6780000000057342000,0x68019f0000107341100,0x62c0000000087423000,0x6341a10000087413100,0x63c0000000087432000,0x6441a20000087422100,0x64c1a300000c7412200,0x6541a40000087431100,0x65c1a500000c7421200]
private def p26_14 : List ℕ := [0x6641a60000087411300,0x69c0000000087315000,0x6700000000057414000,0x6a00000000087351000,0x67c0000000057441000,0x6840000000097513000,0x6880000000087522000,0x68c1a90000007512100,0x6900000000097531000,0x6941aa0000007521100,0x6981ab0000097511200]
def v26 : Array Cell := ((p26_0++p26_1++p26_2++p26_3++p26_4++p26_5++p26_6++p26_7++p26_8++p26_9++p26_10++p26_11++p26_12++p26_13++p26_14).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_0 : p26_0.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_1 : p26_1.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_2 : p26_2.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_3 : p26_3.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_4 : p26_4.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_5 : p26_5.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_6 : p26_6.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_7 : p26_7.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_8 : p26_8.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_9 : p26_9.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_10 : p26_10.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_11 : p26_11.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_12 : p26_12.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_13 : p26_13.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert26_14 : p26_14.all (fun z=> rowOK e27 (2:Fin 7) 5 v27 (readCell z))=true := by decide +kernel
private theorem tests26 : v26.toList.all (rowOK e27 (2:Fin 7) 5 v27)=true := by
  simp only [v26,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert26_0,cert26_1,cert26_2,cert26_3,cert26_4,cert26_5,cert26_6,cert26_7,cert26_8,cert26_9,cert26_10,cert26_11,cert26_12,cert26_13,cert26_14,Bool.and_self]
theorem good26 : Valid e26 v26 := next _ _ _ _ _ good27 tests26
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e25 : List (Edge 7) := (2,4)::e26
private def p25_0 : List ℕ := [0x40000000083355100,0x80010000003345200,0x100030000203354200,0x140040000003344300,0x1c0060000203353300,0x200070000003343400,0x280090000043445100,0x2c00a0000243435200,0x3400c0000153444200,0x3800d00003c3434300,0x4000f0000153443300,0x4401000003c3433400,0x4c0120000044345100,0x500130000244335200,0x580150000154344200,0x5c01600003c4334300,0x640180000154343300,0x6801900003c4333400,0x7001b0000003535100,0x7401c0000093525200,0x7c01e0000083534200,0x8001f0000193524300,0x880210000103533300,0x8c0220000113523400,0x940240000294435100,0x980250000094425200,0xa00270000514434200,0xa40280000004424300]
private def p25_1 : List ℕ := [0xac02a0000794433300,0xb002b0000294423400,0xb802d0000005335100,0xbc02e0000095325200,0xc40300000085334200,0xc80310000195324300,0xd00330000105333300,0xd40340000115323400,0x3003600001d3454100,0x3c0370000353453200,0xe403800001d3452300,0xe80390000153442400,0x5403b00001d4354100,0x6003c0000354353200,0xf803d00001d4352300,0xfc03e0000154342400,0x780400000003544100,0x840410000113543200,0x10c0420000093542300,0x1100430000003532400,0x9c0450000284444100,0xa80460000784443200,0x1200470000504442300,0x1240480000294432400,0xc004a0000005344100,0xcc04b0000115343200,0x13404c0000095342300,0x13804d0000005332400]
private def p25_2 : List ℕ := [0x14004f0000144534100,0x14405000001c4524200,0x14c0520000144533200,0x1500530000344523300,0x1580550000144532300,0x15c05600001c4522400,0x1640580000145434100,0x16805900001c5424200,0x17005b0000145433200,0x17405c0000345423300,0x17c05e0000145432300,0x18005f00001c5422400,0x1040610000103553100,0x1080620000183552200,0x1900630000083551300,0x1940640000003541400,0x1180660000284453100,0x11c0670000004452200,0x1a40680000084451300,0x1a80690000284441400,0x12c06b0000105353100,0x13006c0000185352200,0x1b806d0000085351300,0x1bc06e0000005341400,0x14807000003d4543100,0x15407100003d4542200,0x1cc0720000254541300,0x1d00730000054531400]
private def p25_3 : List ℕ := [0x16c07500003d5443100,0x17807600003d5442200,0x1e00770000255441300,0x1e40780000055431400,0x1ec07a0000005533100,0x1f007b0000215523200,0x1f807d0000005532200,0x1fc07e0000215522300,0x2040800000005531300,0x2080810000095521400,0x240000000053455000,0x480000000054355000,0x6c0000000093545000,0x900000000084445000,0xb40000000095345000,0x20c0000000084535000,0x2100830000104525100,0x2140000000085435000,0x2180850000105425100,0x1000000000083554000,0x1140000000084454000,0x1280000000085354000,0x13c00000000d4544000,0x16000000000d5444000,0x21c00000000d5534000,0x2200870000155524100,0x1c000000000d4553000,0x1c40890000004552100]
private def p25_4 : List ℕ := [0x1c808a00000c4551200,0x1d400000000d5453000,0x1d808b0000005452100,0x1dc08c00000c5451200,0x1e80000000305543000,0x1f408d00003c5542100,0x20008e0000305541200,0x23c0000000095525000,0x23400000000d5552000,0x2380900000195551100,0x2440020000313335300,0x24800500003d3334400,0x24c0080000313333500,0x25000b00000d3425300,0x25400e0000003424400,0x25801100000c3423500,0x25c01400000d4325300,0x2600170000004324400,0x26401a00000c4323500,0x26c09a0000143352400,0x27009b00000c3342500,0x27403a00000c3432500,0x27803f00000c4332500,0x27c0440000093522500,0x2800490000094422500,0x28404e0000095322500,0x28c0a20000113451400,0x2900a30000093441500]
private def p25_5 : List ℕ := [0x2980a50000114351400,0x29c0a60000094341500,0x2a00650000083531500,0x2a406a0000094431500,0x2a806f0000085331500,0x2ac0740000044521500,0x2b00790000045421500,0x2b80ad00000d3346100,0x2bc0ae0000193336200,0x2c40b000000c3436100,0x2c80b10000003426200,0x2d00b300000c4336100,0x2d40b40000004326200,0x2b40000000053356000,0x2c00000000043446000,0x2cc0000000044346000,0x2d80000000043536000,0x2dc0b60000053526100,0x2e000000000d4436000,0x2e40b80000054426100,0x2e80000000045336000,0x2ec0ba0000055326100,0x2f00000000044526000,0x2f40000000045426000,0xc0be0000143364100,0x180bf0000203363200,0x2680c00000083362300,0xdc0c10000053463100]
private def p25_6 : List ℕ := [0xe00c20000143462200,0x2880c30000083461300,0xf00c40000054363100,0xf40c50000144362200,0x2940c60000084361300,0x83365000,0xd80000000053464000,0xec0000000054364000,0x1840000000093563000,0x1880c700000d3562100,0x18c0c80000113561200,0x1980000000084463000,0x19c0c90000154462100,0x1a00ca0000194461200,0x1ac0000000095363000,0x1b00cb00000d5362100,0x1b40cc0000115361200,0x2240000000084562000,0x2280cd0000144561100,0x22c0000000085462000,0x2300ce0000145461100,0x3400cf0000113634100,0x3440d00000053624200,0x34c0d20000113633200,0x3500d30000113623300,0x3580d50000113632300,0x35c0d60000053622400,0x3480d80000203643100]
private def p25_7 : List ℕ := [0x3540d90000203642200,0x36c0da0000143641300,0x3700db0000053631400,0x3780dd0000144633100,0x37c0de00001d4623200,0x3840e00000144632200,0x3880e100001d4622300,0x3900e30000144631300,0x3940e40000054621400,0x3980000000053635000,0x39c0e60000053625100,0x33c0000000083644000,0x3a00000000084634000,0x3a40e80000114624100,0x3600000000083653000,0x3640ea0000053652100,0x3680eb0000053651200,0x37400000000d4643000,0x3800ec0000004642100,0x38c0ed00000d4641200,0x3b800000000d5633000,0x3bc0ee00000c5623100,0x3c40f00000155632100,0x3c80f10000105622200,0x3d00f30000115631200,0x3d40f40000085621300,0x3d80000000054625000,0x3dc0000000085624000]
private def p25_8 : List ℕ := [0x3b00000000084652000,0x3b40f80000054651100,0x3c000000000d5642000,0x3cc0f90000095641100,0x3ec0fa0000116334100,0x3f00fb0000056324200,0x3f80fd0000116333200,0x3fc0fe0000116323300,0x4041000000116332300,0x4081010000056322400,0x3f41030000206343100,0x4001040000206342200,0x4181050000146341300,0x41c1060000056331400,0x4241080000146433100,0x42810900001d6423200,0x43010b0000146432200,0x43410c00001d6422300,0x43c10e0000146431300,0x44010f0000056421400,0x4440000000056335000,0x4481110000056325100,0x3e80000000086344000,0x44c0000000086434000,0x4501130000116424100,0x40c0000000086353000,0x4101150000056352100,0x4141160000056351200]
private def p25_9 : List ℕ := [0x42000000000d6443000,0x42c1170000006442100,0x43811800000d6441200,0x46400000000d6533000,0x46811900000c6523100,0x47011b0000156532100,0x47411c0000106522200,0x47c11e0000116531200,0x48011f0000086521300,0x4840000000056425000,0x4880000000086524000,0x45c0000000086452000,0x4601230000056451100,0x46c00000000d6542000,0x4781240000096541100,0x4940910000183325400,0x49809200000c3324500,0x49c0930000003323600,0x4a009c0000003332600,0x4a409d0000003422600,0x4a809e0000004322600,0x4b012b0000083351500,0x4b412c0000003341600,0x4b80a40000003431600,0x4bc0a70000004331600,0x4c00a80000003521600,0x4c40a90000004421600,0x4c80aa0000005321600]
private def p25_10 : List ℕ := [0x4cc0af0000183326300,0x4ac1340000083361400,0x4d40dc0000053621500,0x4d81070000056321500,0x4e01370000003337100,0x4e41380000003327200,0x4dc0000000003347000,0x4e80000000003437000,0x4ec13a0000003427100,0x4f00000000004337000,0x4f413c0000004327100,0x4f80000000003527000,0x4fc0000000004427000,0x5000000000005327000,0x5040000000053626000,0x5080000000056326000,0x2fc1430000113373100,0x3001440000293372200,0x4d01450000113371300,0x2f80000000053374000,0x3040000000043473000,0x3081460000103472100,0x30c1470000103471200,0x3100000000044373000,0x3141480000104372100,0x3181490000104371200,0x31c0000000043572000,0x32014a0000003571100]
private def p25_11 : List ℕ := [0x32400000000d4472000,0x32814b0000114471100,0x32c0000000045372000,0x33014c0000005371100,0x3a80000000053662000,0x3ac14d0000053661100,0x4540000000056362000,0x45814e0000056361100,0x54014f0000113733100,0x5441500000203723200,0x54c1520000113732200,0x5501530000203722300,0x5581550000113731300,0x55c1560000083721400,0x5600000000053734000,0x5641580000143724100,0x53c0000000093743000,0x54815a0000153742100,0x55415b0000093741200,0x5700000000084733000,0x57415c0000004723100,0x57c15e0000004732100,0x58015f0000044722200,0x5881610000044731200,0x58c1620000054721300,0x5900000000083725000,0x5940000000054724000,0x5680000000053752000]
private def p25_12 : List ℕ := [0x56c1660000083751100,0x5780000000084742000,0x58416700000c4741100,0x5a00000000095723000,0x5a40000000085732000,0x5a81690000095722100,0x5b016b0000085731100,0x5b416c0000095721200,0x5b80000000086623000,0x5bc0000000086632000,0x5c016f0000086622100,0x5c81710000086631100,0x5cc1720000086621200,0x5d41740000117333100,0x5d81750000207323200,0x5e01770000117332200,0x5e41780000207322300,0x5ec17a0000117331300,0x5f017b0000087321400,0x5f40000000057334000,0x5f817d0000147324100,0x5d00000000097343000,0x5dc17f0000157342100,0x5e81800000097341200,0x6040000000087433000,0x6081810000007423100,0x6101830000007432100,0x6141840000047422200]
private def p25_13 : List ℕ := [0x61c1860000047431200,0x6201870000057421300,0x6240000000087325000,0x6280000000057424000,0x5fc0000000057352000,0x60018b0000087351100,0x60c0000000087442000,0x61818c00000c7441100,0x6340000000097523000,0x6380000000087532000,0x63c18e0000097522100,0x6441900000087531100,0x6481910000097521200]
def v25 : Array Cell := ((p25_0++p25_1++p25_2++p25_3++p25_4++p25_5++p25_6++p25_7++p25_8++p25_9++p25_10++p25_11++p25_12++p25_13).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_0 : p25_0.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_1 : p25_1.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_2 : p25_2.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_3 : p25_3.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_4 : p25_4.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_5 : p25_5.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_6 : p25_6.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_7 : p25_7.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_8 : p25_8.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_9 : p25_9.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_10 : p25_10.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_11 : p25_11.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_12 : p25_12.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert25_13 : p25_13.all (fun z=> rowOK e26 (2:Fin 7) 4 v26 (readCell z))=true := by decide +kernel
private theorem tests25 : v25.toList.all (rowOK e26 (2:Fin 7) 4 v26)=true := by
  simp only [v25,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert25_0,cert25_1,cert25_2,cert25_3,cert25_4,cert25_5,cert25_6,cert25_7,cert25_8,cert25_9,cert25_10,cert25_11,cert25_12,cert25_13,Bool.and_self]
theorem good25 : Valid e25 v25 := next _ _ _ _ _ good26 tests25
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e24 : List (Edge 7) := (2,4)::e25
private def p24_0 : List ℕ := [0x40000000093355200,0xc0020000213354300,0x140040000213353400,0x1c0060000203445200,0x240080000503444300,0x2c00a0000503443400,0x3400c0000204345200,0x3c00e0000504344300,0x440100000504343400,0x4c0120000093535200,0x540140000213534300,0x5c0160000213533400,0x640180000204435200,0x6c01a0000504434300,0x7401c0000504433400,0x7c01e0000095335200,0x840200000215334300,0x8c0220000215333400,0x200240000083454200,0x280250000203453300,0x9c0260000083452400,0x380280000084354200,0x400290000204353300,0xac02a0000084352400,0x5002c0000083544200,0x5802d0000203543300,0xbc02e0000083542400,0x680300000794444200]
private def p24_1 : List ℕ := [0x700310000f14443300,0xcc0320000794442400,0x800340000085344200,0x880350000205343300,0xdc0360000085342400,0xe40380000084534200,0xec03a0000204533300,0xf403c0000084532400,0xfc03e0000085434200,0x1040400000205433300,0x10c0420000085432400,0xb40440000213553200,0xb80450000213552300,0x11c0460000093551400,0xc40480000504453200,0xc80490000504452300,0x12c04a0000204451400,0xd404c0000215353200,0xd804d0000215352300,0x13c04e0000095351400,0xe80500000504543200,0xf00510000504542300,0x14c0520000204541400,0x1000540000505443200,0x1080550000505442300,0x15c0560000205441400,0x1640580000215533200,0x16c05a0000215532300]
private def p24_2 : List ℕ := [0x17405c0000095531400,0x1805e0000083455100,0x3005f0000084355100,0x480600000083545100,0x600610000314445100,0x780620000085345100,0x1900630000084535100,0x1980650000085435100,0xb00670000093554100,0xc00680000204454100,0xd00690000095354100,0xe006a0000204544100,0xf806b0000205444100,0x1b406c0000095534100,0x14006e0000314553100,0x14406f00003d4552200,0x1480700000314551300,0x1500710000315453100,0x15407200003d5452200,0x1580730000315451300,0x1600740000315543100,0x16807500003d5542200,0x1700760000315541300,0x1800000000093555000,0x1840000000084455000,0x1880000000095355000,0x18c0000000084545000,0x1940000000085445000]
private def p24_3 : List ℕ := [0x1dc0000000095535000,0x1a800000000d4554000,0x1ac00000000d5454000,0x1b000000000d5544000,0x1d00000000305553000,0x1d40780000485552100,0x1d80790000485551200,0x1e80010000313345300,0x1ec00300003d3344400,0x1f00050000313343500,0x1f40070000313435300,0x1f800900003d3434400,0x1fc00b0000313433500,0x20000d0000314335300,0x20400f00003d4334400,0x2080110000314333500,0x2100830000093352500,0x2140270000203442500,0x21802b0000204342500,0x21c02f0000093532500,0x2200330000204432500,0x2240370000095332500,0x22c08a0000083451500,0x23408c0000084351500,0x2380470000083541500,0x23c04b0000314441500,0x24004f0000085341500,0x2440530000084531500]
private def p24_4 : List ℕ := [0x2480570000085431500,0x25009300000d3346200,0x25809500000d3436200,0x26009700000d4336200,0x24c0990000093356100,0x25409a0000083446100,0x25c09b0000084346100,0x27409c0000093536100,0x27c09e0000084436100,0x2840a00000095336100,0x2680000000043456000,0x26c0000000044356000,0x2700000000043546000,0x27800000000d4446000,0x2800000000045346000,0x2880000000044536000,0x28c0000000045436000,0x80a400000c3364200,0x100a50000003363300,0x20c0a600000c3362400,0x940a70000313463200,0x980a80000313462300,0x2280a90000193461400,0xa40aa0000314363200,0xa80ab0000314362300,0x2300ac0000194361400,0xad0000003365100,0x900ae0000193464100]
private def p24_5 : List ℕ := [0xa00af0000194364100,0x1100b00000183563100,0x1140b10000243562200,0x1180b20000183561300,0x1200b30000204463100,0x1240b40000144462200,0x1280b50000204461300,0x1300b60000185363100,0x1340b70000245362200,0x1380b80000185361300,0x1780000000053465000,0x17c0000000054365000,0x19c0000000083564000,0x1a00000000084464000,0x1a40000000085364000,0x1b800000000d4563000,0x1bc0b90000094562100,0x1c00ba0000094561200,0x1c400000000d5463000,0x1c80bb0000095462100,0x1cc0bc0000095461200,0x2f80bd00000c3634200,0x3000bf0000003633300,0x3080c100000c3632400,0x2fc0c30000313643200,0x3040c40000313642300,0x3180c50000193641400,0x3200c70000314633200]
private def p24_6 : List ℕ := [0x3280c90000314632300,0x3300cb0000194631400,0x3380cd0000003635100,0x2f40cf0000193644100,0x3440d00000194634100,0x30c0d20000183653100,0x3100d30000243652200,0x3140d40000183651300,0x31c0d50000204643100,0x3240d60000144642200,0x32c0d70000204641300,0x3640d80000185633100,0x36c0da0000245632200,0x3740dc0000185631300,0x3340000000053645000,0x3780000000054635000,0x33c0000000083654000,0x3400000000084644000,0x37c0000000085634000,0x35400000000d4653000,0x3580e00000094652100,0x35c0e10000094651200,0x36000000000d5643000,0x3680e20000095642100,0x3700e30000095641200,0x3940e400000c6334200,0x39c0e60000006333300,0x3a40e800000c6332400]
private def p24_7 : List ℕ := [0x3980ea0000316343200,0x3a00eb0000316342300,0x3b40ec0000196341400,0x3bc0ee0000316433200,0x3c40f00000316432300,0x3cc0f20000196431400,0x3d40f40000006335100,0x3900f60000196344100,0x3e00f70000196434100,0x3a80f90000186353100,0x3ac0fa0000246352200,0x3b00fb0000186351300,0x3b80fc0000206443100,0x3c00fd0000146442200,0x3c80fe0000206441300,0x4000ff0000186533100,0x4081010000246532200,0x4101030000186531300,0x3d00000000056345000,0x4140000000056435000,0x3d80000000086354000,0x3dc0000000086444000,0x4180000000086534000,0x3f000000000d6453000,0x3f41070000096452100,0x3f81080000096451200,0x3fc00000000d6543000,0x4041090000096542100]
private def p24_8 : List ℕ := [0x40c10a0000096541200,0x42c07a0000483335400,0x43007b0000483334500,0x43407c0000303333600,0x43808400000d3342600,0x43c08500000d3432600,0x44008600000d4332600,0x4481110000093351600,0x44c08b0000083441600,0x45008d0000084341600,0x45408e0000093531600,0x45808f0000084431600,0x45c0900000095331600,0x4600940000303336300,0x4441190000003361500,0x4680c60000003631500,0x46c0ed0000006331500,0x47411c0000003337200,0x47011e0000003347100,0x48011f0000003437100,0x4881210000004337100,0x4780000000003357000,0x47c0000000003447000,0x4840000000004347000,0x48c0000000003537000,0x4900000000004437000,0x4940000000005337000,0x2640000000053366000]
private def p24_9 : List ℕ := [0x4980000000053636000,0x49c0000000056336000,0x2941280000303373200,0x2981290000303372300,0x46412a0000183371400,0x29012b0000183374100,0x29c12c0000093473100,0x2a012d0000043472200,0x2a412e0000093471300,0x2a812f0000094373100,0x2ac1300000044372200,0x2b01310000094371300,0x2b40000000083375000,0x2b80000000053474000,0x2bc0000000054374000,0x2c00000000093573000,0x2c41320000113572100,0x2c81330000113571200,0x2cc0000000084473000,0x2d01340000094472100,0x2d41350000094471200,0x2d80000000095373000,0x2dc1360000115372100,0x2e01370000115371200,0x3480000000083663000,0x34c1380000003662100,0x3501390000003661200,0x3e40000000086363000]
private def p24_10 : List ℕ := [0x3e813a0000006362100,0x3ec13b0000006361200,0x4f413c0000303733200,0x4fc13e0000303732300,0x5041400000183731400,0x50c1420000183734100,0x4f01440000093743100,0x4f81450000043742200,0x5001460000093741300,0x5201470000094733100,0x5281490000044732200,0x53014b0000094731300,0x5340000000083735000,0x5080000000053744000,0x5380000000054734000,0x5100000000093753000,0x51414f0000113752100,0x5181500000113751200,0x51c0000000084743000,0x5241510000094742100,0x52c1520000094741200,0x54c0000000095733000,0x5541540000115732100,0x55c1560000115731200,0x5600000000086633000,0x5681590000006632100,0x57015b0000006631200,0x57815d0000307333200]
private def p24_11 : List ℕ := [0x58015f0000307332300,0x5881610000187331400,0x5901630000187334100,0x5741650000097343100,0x57c1660000047342200,0x5841670000097341300,0x5a41680000097433100,0x5ac16a0000047432200,0x5b416c0000097431300,0x5b80000000087335000,0x58c0000000057344000,0x5bc0000000057434000,0x5940000000097353000,0x5981700000117352100,0x59c1710000117351200,0x5a00000000087443000,0x5a81720000097442100,0x5b01730000097441200,0x5d00000000097533000,0x5d81750000117532100,0x5e01770000117531200]
def v24 : Array Cell := ((p24_0++p24_1++p24_2++p24_3++p24_4++p24_5++p24_6++p24_7++p24_8++p24_9++p24_10++p24_11).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_0 : p24_0.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_1 : p24_1.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_2 : p24_2.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_3 : p24_3.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_4 : p24_4.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_5 : p24_5.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_6 : p24_6.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_7 : p24_7.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_8 : p24_8.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_9 : p24_9.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_10 : p24_10.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert24_11 : p24_11.all (fun z=> rowOK e25 (2:Fin 7) 4 v25 (readCell z))=true := by decide +kernel
private theorem tests24 : v24.toList.all (rowOK e25 (2:Fin 7) 4 v25)=true := by
  simp only [v24,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert24_0,cert24_1,cert24_2,cert24_3,cert24_4,cert24_5,cert24_6,cert24_7,cert24_8,cert24_9,cert24_10,cert24_11,Bool.and_self]
theorem good24 : Valid e24 v24 := next _ _ _ _ _ good25 tests24
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e23 : List (Edge 7) := (2,3)::e24
private def p23_0 : List ℕ := [0x40000000193355300,0x80010000003354400,0x100030000303445300,0x140040000003444400,0x1c0060000304345300,0x200070000004344400,0x280090000193535300,0x2c00a0000003534400,0x3400c0000304435300,0x3800d0000004434400,0x4000f0000195335300,0x440100000005334400,0x4c0120000183454300,0x500130000193453400,0x580150000184354300,0x5c0160000194353400,0x640180000183544300,0x680190000193543400,0x7001b0000794444300,0x7401c0000784443400,0x7c01e0000185344300,0x8001f0000195343400,0x880210000184534300,0x8c0220000194533400,0x940240000185434300,0x980250000195433400,0xa00270000003553300,0xa40280000183552400]
private def p23_1 : List ℕ := [0xac02a0000004453300,0xb002b0000314452400,0xb802d0000005353300,0xbc02e0000185352400,0xc40300000004543300,0xc80310000314542400,0xd00330000005443300,0xd40340000315442400,0xdc0360000005533300,0xe00370000185532400,0x480390000003455200,0x5403a0000004355200,0x6003b0000003545200,0x6c03c0000494445200,0x7803d0000005345200,0x8403e0000004535200,0x9003f0000005435200,0x9c0400000193554200,0xa80410000304454200,0xb40420000195354200,0xc00430000304544200,0xcc0440000305444200,0xd80450000195534200,0x11c04600000d4553200,0x12004700000c4552300,0x12804900000d5453200,0x12c04a00000c5452300,0x13404c00000d5543200]
private def p23_2 : List ℕ := [0x13804d00000c5542300,0x10004f0000003555100,0x1040500000184455100,0x1080510000005355100,0x10c0520000184545100,0x1100530000185445100,0x1140540000005535100,0x1180550000254554100,0x1240560000255454100,0x1300570000255544100,0x1640580000185553100,0x1680590000005552200,0x17005b00000d3345400,0x17405c00000c3344500,0x17c05e00000d3435400,0x18005f00000c3434500,0x18806100000d4335400,0x18c06200000c4334500,0x1900020000183353500,0x1940050000313443500,0x1980080000314343500,0x19c00b0000183533500,0x1a000e0000314433500,0x1a40110000185333500,0x1a80140000003452500,0x1ac0170000004352500,0x1b001a0000003542500,0x1b401d0000484442500]
private def p23_3 : List ℕ := [0x1b80200000005342500,0x1bc0230000004532500,0x1c00260000005432500,0x16c0710000253346300,0x1780720000253436300,0x1840730000254336300,0x740000003356200,0xc0750000183446200,0x180760000184346200,0x240770000003536200,0x300780000184436200,0x3c0790000005336200,0xe407a0000043456100,0xe807b0000044356100,0xec07c0000043546100,0xf007d0000254446100,0xf407e0000045346100,0xf807f0000044536100,0xfc0800000045436100,0x20808100000d3364300,0x20c08200000c3363400,0x2140840000003463300,0x2180850000183462400,0x2200870000004363300,0x2240880000184362400,0x20408a00000c3365200,0x21008b0000193464200,0x21c08c0000194364200]
private def p23_4 : List ℕ := [0x23808d00000c3563200,0x23c08e00000d3562300,0x24409000000d4463200,0x24809100000c4462300,0x25009300000c5363200,0x25409400000d5362300,0x22c0960000153465100,0x2300970000154365100,0x2340980000103564100,0x2400990000184464100,0x24c09a0000105364100,0x27009b0000044563100,0x27409c0000004562200,0x27c09e0000045463100,0x28009f0000005462200,0x2880a100000d3634300,0x28c0a200000c3633400,0x2940a40000003643300,0x2980a50000183642400,0x2a00a70000004633300,0x2a40a80000184632400,0x2840aa00000c3635200,0x2900ab0000193644200,0x29c0ac0000194634200,0x2b80ad00000c3653200,0x2bc0ae00000d3652300,0x2c40b000000d4643200,0x2c80b100000c4642300]
private def p23_5 : List ℕ := [0x2d00b300000c5633200,0x2d40b400000d5632300,0x2ac0b60000153645100,0x2b00b70000154635100,0x2b40b80000103654100,0x2c00b90000184644100,0x2cc0ba0000105634100,0x2f00bb0000044653100,0x2f40bc0000004652200,0x2fc0be0000045643100,0x3000bf0000005642200,0x3080c100000d6334300,0x30c0c200000c6333400,0x3140c40000006343300,0x3180c50000186342400,0x3200c70000006433300,0x3240c80000186432400,0x3040ca00000c6335200,0x3100cb0000196344200,0x31c0cc0000196434200,0x3380cd00000c6353200,0x33c0ce00000d6352300,0x3440d000000d6443200,0x3480d100000c6442300,0x3500d300000c6533200,0x3540d400000d6532300,0x32c0d60000156345100,0x3300d70000156435100]
private def p23_6 : List ℕ := [0x3340d80000106354100,0x3400d90000186444100,0x34c0da0000106534100,0x3700db0000046453100,0x3740dc0000006452200,0x37c0de0000046543100,0x3800df0000006542200,0x3880e10000003335500,0x38c0e20000193334600,0x39005d0000243343600,0x3940600000243433600,0x3980630000244333600,0x39c0640000003352600,0x3a00650000193442600,0x3a40660000194342600,0x3a80670000003532600,0x3ac0680000194432600,0x3b00690000005332600,0x3840ed0000183336400,0x3b808300000d3362500,0x3bc0a300000d3632500,0x3c00c300000d6332500,0x3b40f10000303337300,0x1c40f200000d3347200,0x1c80f300000d3437200,0x1cc0f400000d4337200,0x1d00f50000093357100,0x1d40f60000083447100]
private def p23_7 : List ℕ := [0x1d80f70000084347100,0x1dc0f80000093537100,0x1e00f90000084437100,0x1e40fa0000095337100,0x2280fb0000043366100,0x2a80fc0000043636100,0x3280fd0000046336100,0x3fc0fe0000003373300,0x4000ff0000193372400,0x3f81010000183374200,0x40c10200000c3473200,0x41010300000d3472300,0x41810500000c4373200,0x41c10600000d4372300,0x4041080000103375100,0x4081090000053474100,0x41410a0000054374100,0x43010b0000093573100,0x43410c0000003572200,0x43c10e0000114473100,0x44010f0000004472200,0x4481110000095373100,0x44c1120000005372200,0x4541140000093663100,0x4581150000003662200,0x4601170000096363100,0x4641180000006362200,0x46c11a0000003733300]
private def p23_8 : List ℕ := [0x47011b0000193732400,0x46811d0000183734200,0x47c11e00000c3743200,0x48011f00000d3742300,0x48812100000c4733200,0x48c12200000d4732300,0x4741240000103735100,0x4781250000053744100,0x4841260000054734100,0x4a01270000093753100,0x4a41280000003752200,0x4ac12a0000114743100,0x4b012b0000004742200,0x4b812d0000095733100,0x4bc12e0000005732200,0x4c41300000096633100,0x4c81310000006632200,0x4d01330000007333300,0x4d41340000197332400,0x4cc1360000187334200,0x4e013700000c7343200,0x4e413800000d7342300,0x4ec13a00000c7433200,0x4f013b00000d7432300,0x4d813d0000107335100,0x4dc13e0000057344100,0x4e813f0000057434100,0x5041400000097353100]
private def p23_9 : List ℕ := [0x5081410000007352200,0x5101430000117443100,0x5141440000007442200,0x51c1460000097533100,0x5201470000007532200]
def v23 : Array Cell := ((p23_0++p23_1++p23_2++p23_3++p23_4++p23_5++p23_6++p23_7++p23_8++p23_9).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_0 : p23_0.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_1 : p23_1.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_2 : p23_2.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_3 : p23_3.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_4 : p23_4.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_5 : p23_5.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_6 : p23_6.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_7 : p23_7.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_8 : p23_8.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert23_9 : p23_9.all (fun z=> rowOK e24 (2:Fin 7) 3 v24 (readCell z))=true := by decide +kernel
private theorem tests23 : v23.toList.all (rowOK e24 (2:Fin 7) 3 v24)=true := by
  simp only [v23,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert23_0,cert23_1,cert23_2,cert23_3,cert23_4,cert23_5,cert23_6,cert23_7,cert23_8,cert23_9,Bool.and_self]
theorem good23 : Valid e23 v23 := next _ _ _ _ _ good24 tests23
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e22 : List (Edge 7) := (2,3)::e23
private def p22_0 : List ℕ := [0x40000000183355400,0xc0020000313445400,0x140040000314345400,0x1c0060000183535400,0x240080000314435400,0x2c00a0000185335400,0x3400c0000313454400,0x3c00e0000314354400,0x440100000313544400,0x4c0120000f04444400,0x540140000315344400,0x5c0160000314534400,0x640180000315434400,0x6c01a0000183553400,0x7401c0000314453400,0x7c01e0000185353400,0x840200000314543400,0x8c0220000315443400,0x940240000185533400,0x300260000183455300,0x380270000184355300,0x400280000183545300,0x480290000314445300,0x5002a0000185345300,0x5802b0000184535300,0x6002c0000185435300,0x6802d0000183554300,0x7002e0000314454300]
private def p22_1 : List ℕ := [0x7802f0000185354300,0x800300000314544300,0x880310000315444300,0x900320000185534300,0xd00330000184553300,0xd80350000185453300,0xe00370000185543300,0xb40390000193555200,0xb803a0000184455200,0xbc03b0000195355200,0xc003c0000184545200,0xc403d0000185445200,0xc803e0000195535200,0xcc03f0000184554200,0xd40400000185454200,0xdc0410000185544200,0x10c0420000195553200,0x1140440000183345500,0x11c0460000183435500,0x1240480000184335500,0x1280010000183354500,0x12c0030000313444500,0x1300050000314344500,0x1340070000183534500,0x1380090000314434500,0x13c00b0000185334500,0x14000d0000183453500,0x14400f0000184353500]
private def p22_2 : List ℕ := [0x1480110000183543500,0x14c0130000314443500,0x1500150000185343500,0x1540170000184533500,0x1580190000185433500,0x1100570000183346400,0x1180580000183436400,0x1200590000184336400,0x5a0000193356300,0x805b0000183446300,0x1005c0000184346300,0x1805d0000193536300,0x2005e0000184436300,0x2805f0000195336300,0x980600000053456200,0x9c0610000054356200,0xa00620000053546200,0xa40630000254446200,0xa80640000055346200,0xac0650000054536200,0xb00660000055436200,0x1a00670000183364400,0x1a80690000183463400,0x1b006b0000184363400,0x19c06d0000193365300,0x1a406e0000183464300,0x1ac06f0000184364300,0x1c40700000193563300]
private def p22_3 : List ℕ := [0x1cc0720000184463300,0x1d40740000195363300,0x1b80760000053465200,0x1bc0770000054365200,0x1c00780000053564200,0x1c80790000254464200,0x1d007a0000055364200,0x1f007b0000054563200,0x1f807d0000055463200,0x20007f0000183634400,0x2080810000183643400,0x2100830000184633400,0x1fc0850000193635300,0x2040860000183644300,0x20c0870000184634300,0x2240880000193653300,0x22c08a0000184643300,0x23408c0000195633300,0x21808e0000053645200,0x21c08f0000054635200,0x2200900000053654200,0x2280910000254644200,0x2300920000055634200,0x2500930000054653200,0x2580950000055643200,0x2600970000186334400,0x2680990000186343400,0x27009b0000186433400]
private def p22_4 : List ℕ := [0x25c09d0000196335300,0x26409e0000186344300,0x26c09f0000186434300,0x2840a00000196353300,0x28c0a20000186443300,0x2940a40000196533300,0x2780a60000056345200,0x27c0a70000056435200,0x2800a80000056354200,0x2880a90000256444200,0x2900aa0000056534200,0x2b00ab0000056453200,0x2b80ad0000056543200,0x2c00af0000193335600,0x2c40450000183344600,0x2c80470000183434600,0x2cc0490000184334600,0x2d004a0000193353600,0x2d404b0000183443600,0x2d804c0000184343600,0x2dc04d0000193533600,0x2e004e0000184433600,0x2e404f0000195333600,0x2bc0ba0000193336500,0x2ec0680000193363500,0x2f00800000193633500,0x2f40980000196333500,0x2e80be0000193337400]
private def p22_5 : List ℕ := [0x15c0bf0000193347300,0x1600c00000193437300,0x1640c10000194337300,0x1680c20000083357200,0x16c0c30000103447200,0x1700c40000104347200,0x1740c50000083537200,0x1780c60000104437200,0x17c0c70000085337200,0x1b40c80000083366200,0x2140c90000083636200,0x2740ca0000086336200,0x3300cb0000193373400,0x32c0cd0000193374300,0x33c0ce0000193473300,0x3440d00000194373300,0x3340d20000083375200,0x3380d30000103474200,0x3400d40000104374200,0x3580d50000083573200,0x3600d70000104473200,0x3680d90000085373200,0x3700db0000083663200,0x3780dd0000086363200,0x3800df0000193733400,0x37c0e10000193734300,0x38c0e20000193743300,0x3940e40000194733300]
private def p22_6 : List ℕ := [0x3840e60000083735200,0x3880e70000103744200,0x3900e80000104734200,0x3a80e90000083753200,0x3b00eb0000104743200,0x3b80ed0000085733200,0x3c00ef0000086633200,0x3c80f10000197333400,0x3c40f30000197334300,0x3d40f40000197343300,0x3dc0f60000197433300,0x3cc0f80000087335200,0x3d00f90000107344200,0x3d80fa0000107434200,0x3f00fb0000087353200,0x3f80fd0000107443200,0x4000ff0000087533200]
def v22 : Array Cell := ((p22_0++p22_1++p22_2++p22_3++p22_4++p22_5++p22_6).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_0 : p22_0.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_1 : p22_1.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_2 : p22_2.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_3 : p22_3.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_4 : p22_4.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_5 : p22_5.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert22_6 : p22_6.all (fun z=> rowOK e23 (2:Fin 7) 3 v23 (readCell z))=true := by decide +kernel
private theorem tests22 : v22.toList.all (rowOK e23 (2:Fin 7) 3 v23)=true := by
  simp only [v22,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert22_0,cert22_1,cert22_2,cert22_3,cert22_4,cert22_5,cert22_6,Bool.and_self]
theorem good22 : Valid e22 v22 := next _ _ _ _ _ good23 tests22
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e21 : List (Edge 7) := (1,6)::e22
private def p21_0 : List ℕ := [0x184355400,0x40000000314445400,0x80000000315345400,0x20000304345410,0xc0000000184535400,0x100000000315435400,0x40000304435410,0x50000195335410,0x4335420,0x180000000314454400,0x1c0000000315354400,0x70000304354410,0x200000000314544400,0x240000000f05444400,0x90000f14444410,0xa0000305344410,0x4344420,0x2c0000000315534400,0xb0000304534410,0xc0000305434410,0x4434420,0x5334420,0x4334430,0x340000000184553400,0x380000000315453400,0xe0000304453410,0xf0000195353410,0x4353420]
private def p21_1 : List ℕ := [0x400000000315543400,0x100000304543410,0x110000305443410,0x4443420,0x5343420,0x4343430,0x120000195533410,0x4533420,0x5433420,0x4433430,0x5333430,0x4333440,0x4c0000000184455300,0x500000000185355300,0x140000194355310,0x540000000184545300,0x580000000315445300,0x160000304445310,0x170000195345310,0x4345320,0x600000000185535300,0x180000194535310,0x190000195435310,0x4435320,0x5335320,0x4335330,0x680000000184554300,0x6c0000000315454300]
private def p21_2 : List ℕ := [0x1b0000304454310,0x1c0000195354310,0x4354320,0x740000000315544300,0x1d0000304544310,0x1e0000305444310,0x4444320,0x5344320,0x4344330,0x1f0000195534310,0x4534320,0x5434320,0x4434330,0x5334330,0x4334340,0x800000000185553300,0x200000194553310,0x210000195453310,0x4453320,0x5353320,0x4353330,0x220000195543310,0x4543320,0x5443320,0x4443330,0x5343330,0x4343340,0x5533320]
private def p21_3 : List ℕ := [0x4533330,0x5433330,0x4433340,0x5333340,0x4333350,0x8c0000000194555200,0x900000000185455200,0x240000194455210,0x250000185355210,0x4355220,0x980000000185545200,0x260000194545210,0x270000195445210,0x4445220,0x5345220,0x4345230,0x280000185535210,0x4535220,0x5435220,0x4435230,0x5335230,0x4335240,0xa40000000185554200,0x290000194554210,0x2a0000195454210,0x4454220,0x5354220,0x4354230]
private def p21_4 : List ℕ := [0x2b0000195544210,0x4544220,0x5444220,0x4444230,0x5344230,0x4344240,0x5534220,0x4534230,0x5434230,0x4434240,0x5334240,0x4334250,0x2c0000185553210,0x4553220,0x5453220,0x4453230,0x5353230,0x4353240,0x5543220,0x4543230,0x5443230,0x4443240,0x5343240,0x4343250,0x5533230,0x4533240,0x5433240,0x4433250]
private def p21_5 : List ℕ := [0x5333250,0x4333260,0xb40000000184345500,0xb80000000184435500,0xbc0000000185335500,0x2f0000194335510,0xc00000000184354500,0xc40000000314444500,0xc80000000315344500,0x320000304344510,0xcc0000000184534500,0xd00000000315434500,0x340000304434510,0x350000195334510,0x4334520,0xd80000000184453500,0xdc0000000185353500,0x370000194353510,0xe00000000184543500,0xe40000000315443500,0x390000304443510,0x3a0000195343510,0x4343520,0xec0000000185533500,0x3b0000194533510,0x3c0000195433510,0x4433520,0x5333520]
private def p21_6 : List ℕ := [0x4333530,0xf40000000184346400,0xf80000000184436400,0xfc0000000185336400,0x3f0000194336410,0x1000000000194356300,0x1040000000184446300,0x1080000000185346300,0x420000194346310,0x10c0000000194536300,0x1100000000185436300,0x440000194436310,0x450000185336310,0x4336320,0x1180000000054456200,0x11c0000000055356200,0x470000044356210,0x1200000000054546200,0x1240000000255446200,0x490000244446210,0x4a0000045346210,0x4346220,0x12c0000000055536200,0x4b0000044536210,0x4c0000045436210,0x4436220,0x5336220,0x4336230]
private def p21_7 : List ℕ := [0x1340000000184364400,0x1380000000184463400,0x13c0000000185363400,0x4f0000194363410,0x1400000000194365300,0x1440000000184464300,0x1480000000185364300,0x520000194364310,0x14c0000000194563300,0x1500000000185463300,0x540000194463310,0x550000185363310,0x4363320,0x1580000000054465200,0x15c0000000055365200,0x570000044365210,0x1600000000054564200,0x1640000000255464200,0x590000244464210,0x5a0000045364210,0x4364220,0x16c0000000055563200,0x5b0000044563210,0x5c0000045463210,0x4463220,0x5363220,0x4363230,0x1740000000184634400]
private def p21_8 : List ℕ := [0x1780000000184643400,0x17c0000000185633400,0x5f0000194633410,0x1800000000194635300,0x1840000000184644300,0x1880000000185634300,0x620000194634310,0x18c0000000194653300,0x1900000000185643300,0x640000194643310,0x650000185633310,0x4633320,0x1980000000054645200,0x19c0000000055635200,0x670000044635210,0x1a00000000054654200,0x1a40000000255644200,0x690000244644210,0x6a0000045634210,0x4634220,0x1ac0000000055653200,0x6b0000044653210,0x6c0000045643210,0x4643220,0x5633220,0x4633230,0x140000000186335400,0x280000000316344400]
private def p21_9 : List ℕ := [0x300000000316434400,0x6d0000196334410,0x3c0000000186353400,0x440000000316443400,0x6e0000196343410,0x480000000186533400,0x6f0000196433410,0x6333420,0x5c0000000186345300,0x640000000186435300,0x700000186335310,0x700000000186354300,0x780000000316444300,0x710000196344310,0x7c0000000186534300,0x720000196434310,0x6334320,0x840000000186453300,0x730000186353310,0x880000000186543300,0x740000196443310,0x6343320,0x750000186533310,0x6433320,0x6333330,0x940000000196355200,0x9c0000000186445200,0x760000046345210]
private def p21_10 : List ℕ := [0xa00000000196535200,0x770000046435210,0x6335220,0xa80000000186454200,0x780000046354210,0xac0000000186544200,0x790000246444210,0x6344220,0x7a0000046534210,0x6434220,0x6334230,0xb00000000196553200,0x7b0000046453210,0x6353220,0x7c0000046543210,0x6443220,0x6343230,0x6533220,0x6433230,0x6333240,0x1f40000000194335600,0x1f80000000184344600,0x1fc0000000184434600,0x2000000000185334600,0x800000194334610,0x2040000000194353600,0x2080000000184443600,0x20c0000000185343600]
private def p21_11 : List ℕ := [0x830000194343610,0x2100000000194533600,0x2140000000185433600,0x850000194433610,0x860000185333610,0x4333620,0x21c0000000194336500,0x2200000000194363500,0x2240000000194633500,0xd40000000186334500,0xe80000000186343500,0xf00000000186433500,0x8a0000186333510,0x22c0000000194337400,0x2300000000194347300,0x2340000000194437300,0x2380000000195337300,0x8e0000184337310,0x23c0000000084357200,0x2400000000104447200,0x2440000000105347200,0x910000114347210,0x2480000000084537200,0x24c0000000105437200,0x930000114437210,0x940000095337210,0x4337220,0x2540000000084366200]
private def p21_12 : List ℕ := [0x2580000000084636200,0x1140000000196336300,0x1280000000056346200,0x1300000000056436200,0x970000096336210,0x2600000000194373400,0x2640000000194374300,0x2680000000194473300,0x26c0000000195373300,0x9b0000184373310,0x2700000000084375200,0x2740000000104474200,0x2780000000105374200,0x9e0000114374210,0x27c0000000084573200,0x2800000000105473200,0xa00000114473210,0xa10000095373210,0x4373220,0x2880000000084663200,0x1540000000196363300,0x1680000000056364200,0x1700000000056463200,0xa30000096363210,0x2900000000194733400,0x2940000000194734300,0x2980000000194743300,0x29c0000000195733300]
private def p21_13 : List ℕ := [0xa70000184733310,0x2a00000000084735200,0x2a40000000104744200,0x2a80000000105734200,0xaa0000114734210,0x2ac0000000084753200,0x2b00000000105743200,0xac0000114743210,0xad0000095733210,0x4733220,0x1940000000196633300,0x1a80000000056634200,0x1b00000000056643200,0xae0000096633210,0x1b40000000187334400,0x1b80000000187343400,0x1bc0000000187433400,0xaf0000187333410,0x1c00000000197335300,0x1c40000000187344300,0x1c80000000187434300,0xb00000187334310,0x1cc0000000197353300,0x1d00000000187443300,0xb10000187343310,0x1d40000000197533300,0xb20000187433310,0x7333320]
private def p21_14 : List ℕ := [0x1d80000000057345200,0x1dc0000000057435200,0xb30000097335210,0x1e00000000057354200,0x1e40000000257444200,0xb40000117344210,0x1e80000000057534200,0xb50000117434210,0x7334220,0x1ec0000000057453200,0xb60000097353210,0x1f00000000057543200,0xb70000117443210,0x7343220,0xb80000097533210,0x7433220,0x7333230]
def v21 : Array Cell := ((p21_0++p21_1++p21_2++p21_3++p21_4++p21_5++p21_6++p21_7++p21_8++p21_9++p21_10++p21_11++p21_12++p21_13++p21_14).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_0 : p21_0.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_1 : p21_1.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_2 : p21_2.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_3 : p21_3.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_4 : p21_4.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_5 : p21_5.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_6 : p21_6.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_7 : p21_7.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_8 : p21_8.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_9 : p21_9.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_10 : p21_10.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_11 : p21_11.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_12 : p21_12.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_13 : p21_13.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert21_14 : p21_14.all (fun z=> rowOK e22 (1:Fin 7) 6 v22 (readCell z))=true := by decide +kernel
private theorem tests21 : v21.toList.all (rowOK e22 (1:Fin 7) 6 v22)=true := by
  simp only [v21,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert21_0,cert21_1,cert21_2,cert21_3,cert21_4,cert21_5,cert21_6,cert21_7,cert21_8,cert21_9,cert21_10,cert21_11,cert21_12,cert21_13,cert21_14,Bool.and_self]
theorem good21 : Valid e21 v21 := next _ _ _ _ _ good22 tests21
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e20 : List (Edge 7) := (1,6)::e21
private def p20_0 : List ℕ := [0x185355400,0x40000000315445400,0xc0020000605345410,0x100000000185535400,0x180050000605435410,0x200070000185335420,0x240000000315454400,0x2c00a0000605354410,0x300000000315544400,0x3800d0001e15444410,0x4000f0000315344420,0x480110000605534410,0x500130000315434420,0x580150000005334430,0x5c0000000185553400,0x640180000605453410,0x6c01a0000185353420,0x7401c0000605543410,0x7c01e0000315443420,0x840200000005343430,0x8c0220000185533420,0x940240000005433430,0x9c0260000005333440,0xa00000000185455300,0xa80290000315355310,0xac0000000185545300,0xb402c0000605445310,0xbc02e0000185345320]
private def p20_1 : List ℕ := [0xc40300000315535310,0xcc0320000185435320,0xd40340000005335330,0xd80000000185554300,0xe00370000605454310,0xe80390000185354320,0xf003b0000605544310,0xf803d0000315444320,0x10003f0000005344330,0x1080410000185534320,0x1100430000005434330,0x1180450000005334340,0x1200470000315553310,0x1280490000185453320,0x13004b0000005353330,0x13804d0000185543320,0x14004f0000005443330,0x1480510000005343340,0x1500530000005533330,0x1580550000005433340,0x1600570000005333350,0x1640000000195555200,0x16c05a0000315455210,0x17405c0000195355220,0x17c05e0000315545210,0x1840600000185445220,0x18c0620000005345230,0x1940640000195535220]
private def p20_2 : List ℕ := [0x19c0660000005435230,0x1a40680000005335240,0x1ac06a0000315554210,0x1b406c0000185454220,0x1bc06e0000005354230,0x1c40700000185544220,0x1cc0720000005444230,0x1d40740000005344240,0x1dc0760000005534230,0x1e40780000005434240,0x1ec07a0000005334250,0x1f407c0000195553220,0x1fc07e0000005453230,0x2040800000005353240,0x20c0820000005543230,0x2140840000005443240,0x21c0860000005343250,0x2240880000005533240,0x22c08a0000005433250,0x23408c0000005333260,0x2380000000185345500,0x23c0000000185435500,0x2440900000315335510,0x2480000000185354500,0x24c0000000315444500,0x2540940000605344510,0x2580000000185534500,0x2600970000605434510]
private def p20_3 : List ℕ := [0x2680990000185334520,0x26c0000000185453500,0x27409c0000315353510,0x2780000000185543500,0x28009f0000605443510,0x2880a10000185343520,0x2900a30000315533510,0x2980a50000185433520,0x2a00a70000005333530,0x2a40000000185346400,0x2a80000000185436400,0x2b00ab0000315336410,0x2b40000000195356300,0x2b80000000185446300,0x2c00af0000315346310,0x2c40000000195536300,0x2cc0b20000315436310,0x2d40b40000195336320,0x2d80000000055456200,0x2e00b70000085356210,0x2e40000000055546200,0x2ec0ba0000485446210,0x2f40bc0000055346220,0x2fc0be0000085536210,0x3040c00000055436220,0x30c0c20000005336230,0x3100000000185364400,0x3140000000185463400]
private def p20_4 : List ℕ := [0x31c0c60000315363410,0x3200000000195365300,0x3240000000185464300,0x32c0ca0000315364310,0x3300000000195563300,0x3380cd0000315463310,0x3400cf0000195363320,0x3440000000055465200,0x34c0d20000085365210,0x3500000000055564200,0x3580d50000485464210,0x3600d70000055364220,0x3680d90000085563210,0x3700db0000055463220,0x3780dd0000005363230,0x37c0000000185634400,0x3800000000185643400,0x3880e10000315633410,0x38c0000000195635300,0x3900000000185644300,0x3980e50000315634310,0x39c0000000195653300,0x3a40e80000315643310,0x3ac0ea0000195633320,0x3b00000000055645200,0x3b80ed0000085635210,0x3bc0000000055654200,0x3c40f00000485644210]
private def p20_5 : List ℕ := [0x3cc0f20000055634220,0x3d40f40000085653210,0x3dc0f60000055643220,0x3e40f80000005633230,0x80000000316345400,0x140000000316435400,0x1c0fa0000316335410,0x280000000316354400,0x340000000f06444400,0x3c0fb0000606344410,0x440000000316534400,0x4c0fc0000606434410,0x540fd0000186334420,0x600000000316453400,0x680fe0000316353410,0x700000000316543400,0x780ff0000606443410,0x801000000186343420,0x881010000316533410,0x901020000186433420,0x981030000006333430,0xa40000000186355300,0xb00000000316445300,0xb81040000316345310,0xc00000000186535300,0xc81050000316435310,0xd01060000196335320,0xdc0000000316454300]
private def p20_6 : List ℕ := [0xe41070000316354310,0xec0000000316544300,0xf41080000606444310,0xfc1090000186344320,0x10410a0000316534310,0x10c10b0000186434320,0x11410c0000006334330,0x11c0000000186553300,0x12410d0000316453310,0x12c10e0000196353320,0x13410f0000316543310,0x13c1100000186443320,0x1441110000006343330,0x14c1120000196533320,0x1541130000006433330,0x15c1140000006333340,0x1680000000186455200,0x1701150000306355210,0x1780000000186545200,0x1801160000316445210,0x1881170000056345220,0x1901180000306535210,0x1981190000056435220,0x1a011a0000006335230,0x1a80000000186554200,0x1b011b0000316454210,0x1b811c0000056354220,0x1c011d0000316544210]
private def p20_7 : List ℕ := [0x1c811e0000256444220,0x1d011f0000006344230,0x1d81200000056534220,0x1e01210000006434230,0x1e81220000006334240,0x1f01230000306553210,0x1f81240000056453220,0x2001250000006353230,0x2081260000056543220,0x2101270000006443230,0x2181280000006343240,0x2201290000006533230,0x22812a0000006433240,0x23012b0000006333250,0x4b00000000195335600,0x4b40000000185344600,0x4b80000000185434600,0x4c012f0000315334610,0x4c40000000195353600,0x4c80000000185443600,0x4d01330000315343610,0x4d40000000195533600,0x4dc1360000315433610,0x4e41380000195333620,0x4e80000000195336500,0x4ec0000000195363500,0x4f00000000195633500,0x2400000000186335500]
private def p20_8 : List ℕ := [0x2500000000316344500,0x25c0000000316434500,0x26413d0000316334510,0x2700000000186353500,0x27c0000000316443500,0x28413e0000316343510,0x28c0000000186533500,0x29413f0000316433510,0x29c1400000196333520,0x5040000000195337400,0x5080000000195347300,0x50c0000000195437300,0x5141440000305337310,0x5180000000085357200,0x51c0000000105447200,0x5241480000215347210,0x5280000000085537200,0x53014b0000215437210,0x53814d0000085337220,0x53c0000000085366200,0x5400000000085636200,0x2ac0000000186336400,0x2bc0000000186346300,0x2c80000000186436300,0x2d01510000306336310,0x2dc0000000056356200,0x2e80000000256446200,0x2f01520000086346210]
private def p20_9 : List ℕ := [0x2f80000000056536200,0x3001530000086436210,0x3081540000086336220,0x5540000000195373400,0x5580000000195374300,0x55c0000000195473300,0x5641580000305373310,0x5680000000085375200,0x56c0000000105474200,0x57415c0000215374210,0x5780000000085573200,0x58015f0000215473210,0x5881610000085373220,0x58c0000000085663200,0x3180000000186363400,0x3280000000186364300,0x3340000000186463300,0x33c1640000306363310,0x3480000000056365200,0x3540000000256464200,0x35c1650000086364210,0x3640000000056563200,0x36c1660000086463210,0x3741670000086363220,0x5a00000000195733400,0x5a40000000195734300,0x5a80000000195743300,0x5b016b0000305733310]
private def p20_10 : List ℕ := [0x5b40000000085735200,0x5b80000000105744200,0x5c016f0000215734210,0x5c40000000085753200,0x5cc1720000215743210,0x5d41740000085733220,0x3840000000186633400,0x3940000000186634300,0x3a00000000186643300,0x3a81760000306633310,0x3b40000000056635200,0x3c00000000256644200,0x3c81770000086634210,0x3d00000000056653200,0x3d81780000086643210,0x3e01790000086633220,0x3e80000000187335400,0x3ec0000000317344400,0x3f00000000317434400,0x3f417a0000317334410,0x3f80000000187353400,0x3fc0000000317443400,0x40017b0000317343410,0x4040000000187533400,0x40817c0000317433410,0x40c17d0000197333420,0x4100000000187345300,0x4140000000187435300]
private def p20_11 : List ℕ := [0x41817e0000307335310,0x41c0000000187354300,0x4200000000317444300,0x42417f0000317344310,0x4280000000187534300,0x42c1800000317434310,0x4301810000197334320,0x4340000000187453300,0x4381820000307353310,0x43c0000000187543300,0x4401830000317443310,0x4441840000197343320,0x4481850000307533310,0x44c1860000197433320,0x4501870000007333330,0x4540000000197355200,0x4580000000187445200,0x45c1880000087345210,0x4600000000197535200,0x4641890000087435210,0x46818a0000087335220,0x46c0000000187454200,0x47018b0000087354210,0x4740000000187544200,0x47818c0000487444210,0x47c18d0000107344220,0x48018e0000087534210,0x48418f0000107434220]
private def p20_12 : List ℕ := [0x4881900000007334230,0x48c0000000197553200,0x4901910000087453210,0x4941920000087353220,0x4981930000087543210,0x49c1940000107443220,0x4a01950000007343230,0x4a41960000087533220,0x4a81970000007433230,0x4ac1980000007333240]
def v20 : Array Cell := ((p20_0++p20_1++p20_2++p20_3++p20_4++p20_5++p20_6++p20_7++p20_8++p20_9++p20_10++p20_11++p20_12).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_0 : p20_0.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_1 : p20_1.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_2 : p20_2.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_3 : p20_3.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_4 : p20_4.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_5 : p20_5.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_6 : p20_6.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_7 : p20_7.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_8 : p20_8.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_9 : p20_9.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_10 : p20_10.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_11 : p20_11.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert20_12 : p20_12.all (fun z=> rowOK e21 (1:Fin 7) 6 v21 (readCell z))=true := by decide +kernel
private theorem tests20 : v20.toList.all (rowOK e21 (1:Fin 7) 6 v21)=true := by
  simp only [v20,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert20_0,cert20_1,cert20_2,cert20_3,cert20_4,cert20_5,cert20_6,cert20_7,cert20_8,cert20_9,cert20_10,cert20_11,cert20_12,Bool.and_self]
theorem good20 : Valid e20 v20 := next _ _ _ _ _ good21 tests20
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e19 : List (Edge 7) := (1,5)::e20
private def p19_0 : List ℕ := [0x185455400,0x40000000315545400,0x80010000905445410,0x100030000485535410,0x140040000495435420,0x180000000315554400,0x1c0060000905454410,0x240080001b15544410,0x280090001b05444420,0x3000b0000915534420,0x3400c0000305434430,0x3c00e0000485553410,0x4000f0000495453420,0x480110000915543420,0x4c0120000305443430,0x540140000195533430,0x580150000005433440,0x5c0000000185555300,0x600170000495455310,0x680190000485545310,0x6c01a0000495445320,0x7401c0000485535320,0x7801d0000195435330,0x8001f0000485554310,0x840200000495454320,0x8c0220000915544320,0x900230000305444330,0x980250000195534330]
private def p19_1 : List ℕ := [0x9c0260000005434340,0xa40280000485553320,0xa80290000195453330,0xb002b0000195543330,0xb402c0000005443340,0xbc02e0000005533340,0xc002f0000005433350,0xc80310000195555210,0xcc0320000185455220,0xd40340000485545220,0xd80350000195445230,0xe00370000185535230,0xe40380000005435240,0xec03a0000485554220,0xf003b0000195454230,0xf803d0000195544230,0xfc03e0000005444240,0x1040400000005534240,0x1080410000005434250,0x1100430000185553230,0x1140440000005453240,0x11c0460000005543240,0x1200470000005443250,0x1280490000005533250,0x12c04a0000005433260,0x1300000000185445500,0x1340000000185535500,0x13804d0000495435510]
private def p19_2 : List ℕ := [0x13c0000000185454500,0x1400000000315544500,0x1440500000905444510,0x14c0520000485534510,0x1500530000495434520,0x1540000000185553500,0x1580550000495453510,0x1600570000485543510,0x1640580000495443520,0x16c05a0000485533520,0x17005b0000195433530,0x1740000000185446400,0x1780000000185536400,0x17c05e0000495436410,0x1800000000195456300,0x1840000000185546300,0x1880610000495446310,0x1900630000195536310,0x1940640000185436320,0x1980000000055556200,0x19c06600000c5456210,0x1a406800004c5546210,0x1a806900004d5446220,0x1b006b00000d5536220,0x1b406c0000045436230,0x1b80000000185464400,0x1bc0000000185563400,0x1c006f0000495463410]
private def p19_3 : List ℕ := [0x1c40000000195465300,0x1c80000000185564300,0x1cc0720000495464310,0x1d40740000195563310,0x1d80750000185463320,0x1dc0000000055565200,0x1e007700000c5465210,0x1e807900004c5564210,0x1ec07a00004d5464220,0x1f407c00000d5563220,0x1f807d0000045463230,0xc0000000185635400,0x200000000315644400,0x2c07f0000485634410,0x380000000185653400,0x440800000485643410,0x500810000485633420,0x640000000185645300,0x700820000195635310,0x7c0000000185654300,0x880830000485644310,0x940840000485634320,0xa00850000195653310,0xac0860000485643320,0xb80870000185633330,0xc40000000195655200,0xd008800002d5645210,0xdc0890000215635220]
private def p19_4 : List ℕ := [0xe808a00002d5654210,0xf408b0000315644220,0x10008c0000045634230,0x10c08d0000215653220,0x11808e0000045643230,0x12408f0000005633240,0x2400000000316445400,0x2440000000316535400,0x2480910000006435410,0x24c0000000316454400,0x2500000000f06544400,0x2540940000916444410,0x25c0960000906534410,0x2600970000496434420,0x2640000000316553400,0x2680990000006453410,0x27009b0000906543410,0x27409c0000496443420,0x27c09e0000486533420,0x28009f0000196433430,0x2840000000186455300,0x2880000000316545300,0x28c0a20000006445310,0x2940a40000496535310,0x2980a50000186435320,0x29c0000000316554300,0x2a00a70000006454310,0x2a80a90000906544310]
private def p19_5 : List ℕ := [0x2ac0aa0000496444320,0x2b40ac0000486534320,0x2b80ad0000196434330,0x2c00af0000496553310,0x2c40b00000186453320,0x2cc0b20000486543320,0x2d00b30000196443330,0x2d80b50000186533330,0x2dc0b60000006433340,0x2e00000000186555200,0x2e40b80000186455210,0x2ec0ba0000496545210,0x2f00bb00002c6445220,0x2f80bd0000356535220,0x2fc0be0000046435230,0x3040c00000496554210,0x3080c100002c6454220,0x3100c300000c6544220,0x3140c40000246444230,0x31c0c60000046534230,0x3200c70000006434240,0x3280c90000356553220,0x32c0ca0000046453230,0x3340cc0000046543230,0x3380cd0000006443240,0x3400cf0000006533240,0x3440d00000006433250,0x3480000000195435600]
private def p19_6 : List ℕ := [0x34c0000000185444600,0x3500000000185534600,0x3540d40000495434610,0x3580000000195453600,0x35c0000000185543600,0x3600d70000495443610,0x3680d90000195533610,0x36c0da0000185433620,0x3700000000195436500,0x3740000000195463500,0x1480000000185634500,0x15c0000000185643500,0x1680de0000195633510,0x37c0000000186435500,0x3800000000316444500,0x3840000000316534500,0x3880e10000006434510,0x38c0000000186453500,0x3900000000316543500,0x3940e40000006443510,0x39c0e60000496533510,0x3a00e70000186433520,0x3a40000000195437400,0x3a80000000195447300,0x3ac0000000195537300,0x3b00eb0000485437310,0x3b40000000085457200,0x3b80000000105547200]
private def p19_7 : List ℕ := [0x3bc0ee0000315447210,0x3c40f00000295537210,0x3c80f10000285437220,0x3cc0000000085466200,0x18c0000000195636300,0x1a00000000055646200,0x1ac0f40000005636210,0x3d40000000186436400,0x3d80000000186446300,0x3dc0000000186536300,0x3e00f70000186436310,0x3e40000000056456200,0x3e80000000256546200,0x3ec0fa00002c6446210,0x3f40fc00000c6536210,0x3f80fd0000006436220,0x3fc0000000195473400,0x4000000000195474300,0x4040000000195573300,0x4081010000485473310,0x40c0000000085475200,0x4100000000105574200,0x4141040000315474210,0x41c1060000295573210,0x4201070000285473220,0x1d00000000195663300,0x1e40000000055664200,0x1f01090000005663210]
private def p19_8 : List ℕ := [0x4280000000186463400,0x42c0000000186464300,0x4300000000186563300,0x43410c0000186463310,0x4380000000056465200,0x43c0000000256564200,0x44010f00002c6464210,0x44811100000c6563210,0x44c1120000006463220,0x1fc0000000185734400,0x2000000000185743400,0x2041140000195733410,0x2080000000195735300,0x20c0000000185744300,0x2101150000195734310,0x2140000000195753300,0x2181160000195743310,0x21c1170000495733320,0x2200000000055745200,0x2241180000005735210,0x2280000000055754200,0x22c1190000385744210,0x23011a00001c5734220,0x23411b0000005753210,0x23811c00001c5743220,0x23c11d0000095733230,0x2580000000316634400,0x26c0000000316643400]
private def p19_9 : List ℕ := [0x27811e0000496633410,0x2900000000186635300,0x2a40000000316644300,0x2b011f0000496634310,0x2bc0000000186653300,0x2c81200000496643310,0x2d41210000496633320,0x2e80000000186645200,0x2f41220000346635210,0x3000000000186654200,0x30c12300000d6644210,0x31812400000d6634220,0x3241250000346653210,0x33012600000d6643220,0x33c1270000096633230,0x4a00000000187435400,0x4a40000000317444400,0x4a80000000317534400,0x4ac12a0000007434410,0x4b00000000187453400,0x4b40000000317543400,0x4b812d0000007443410,0x4c012f0000497533410,0x4c41300000187433420,0x4c80000000187445300,0x4cc0000000187535300,0x4d01330000187435310,0x4d40000000187454300]
private def p19_10 : List ℕ := [0x4d80000000317544300,0x4dc1360000007444310,0x4e41380000497534310,0x4e81390000187434320,0x4ec0000000187553300,0x4f013b0000187453310,0x4f813d0000497543310,0x4fc13e0000187443320,0x5041400000497533320,0x5081410000187433330,0x50c0000000197455200,0x5100000000187545200,0x5141440000117445210,0x51c1460000207535210,0x5201470000007435220,0x5240000000187554200,0x5281490000117454210,0x53014b0000307544210,0x53414c0000397444220,0x53c14e0000087534220,0x54014f0000117434230,0x5481510000207553210,0x54c1520000007453220,0x5541540000087543220,0x5581550000117443230,0x5601570000097533230,0x5641580000007433240]
def v19 : Array Cell := ((p19_0++p19_1++p19_2++p19_3++p19_4++p19_5++p19_6++p19_7++p19_8++p19_9++p19_10).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_0 : p19_0.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_1 : p19_1.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_2 : p19_2.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_3 : p19_3.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_4 : p19_4.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_5 : p19_5.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_6 : p19_6.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_7 : p19_7.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_8 : p19_8.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_9 : p19_9.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert19_10 : p19_10.all (fun z=> rowOK e20 (1:Fin 7) 5 v20 (readCell z))=true := by decide +kernel
private theorem tests19 : v19.toList.all (rowOK e20 (1:Fin 7) 5 v20)=true := by
  simp only [v19,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert19_0,cert19_1,cert19_2,cert19_3,cert19_4,cert19_5,cert19_6,cert19_7,cert19_8,cert19_9,cert19_10,Bool.and_self]
theorem good19 : Valid e19 v19 := next _ _ _ _ _ good20 tests19
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e18 : List (Edge 7) := (1,5)::e19
private def p18_0 : List ℕ := [0x185555400,0x80010000c05545410,0x100030000915535420,0x180050000c05554410,0x200070003605544420,0x280090000c05534430,0x3000b0000915553420,0x3800d0000c05543430,0x4000f0000185533440,0x480110000615555310,0x500130000915545320,0x580150000615535330,0x600170000915554320,0x680190000c05544330,0x7001b0000185534340,0x7801d0000615553330,0x8001f0000185543340,0x880210000005533350,0x900230000305555220,0x980250000615545230,0xa00270000195535240,0xa80290000615554230,0xb002b0000185544240,0xb802d0000005534250,0xc002f0000195553240,0xc80310000005543250,0xd00330000005533260,0xd40000000185545500]
private def p18_1 : List ℕ := [0xdc0360000615535510,0xe00000000185554500,0xe80390000c05544510,0xf003b0000915534520,0xf803d0000615553510,0x10003f0000915543520,0x1080410000615533530,0x10c0000000185546400,0x1140440000615536410,0x1180000000195556300,0x1200470000615546310,0x1280490000305536320,0x13004b0000105556210,0x13804d0000995546220,0x14004f0000105536230,0x1440000000185564400,0x14c0520000615563410,0x1500000000195565300,0x1580550000615564310,0x1600570000305563320,0x1680590000105565210,0x17005b0000995564220,0x17805d0000105563230,0x40000000315645400,0xc05f0000305635410,0x140000000315654400,0x1c0600001815644410,0x240610000d95634420]
private def p18_2 : List ℕ := [0x2c0620000305653410,0x340630000d95643420,0x3c0640000615633430,0x440000000185655300,0x4c0650000305645310,0x540660000605635320,0x5c0670000305654310,0x640680000d95644320,0x6c0690000615634330,0x7406a0000605653320,0x7c06b0000615643330,0x8406c0000195633340,0x8c06d0000005655210,0x9406e0000745645220,0x9c06f0000385635230,0xa40700000745654220,0xac0710000185644230,0xb40720000055634240,0xbc0730000385653230,0xc40740000055643240,0xcc0750000005633250,0x1d80000000316545400,0x1e00770000306535410,0x1e40000000316554400,0x1ec07a0001816544410,0x1f407c0000d96534420,0x1fc07e0000306553410,0x2040800000d96543420]
private def p18_3 : List ℕ := [0x20c0820000616533430,0x2100000000186555300,0x2180850000306545310,0x2200870000606535320,0x2280890000306554310,0x23008b0000d96544320,0x23808d0000616534330,0x24008f0000606553320,0x2480910000616543330,0x2500930000196533340,0x2580950000006555210,0x2600970000746545220,0x2680990000386535230,0x27009b0000746554220,0x27809d0000186544230,0x28009f0000056534240,0x2880a10000386553230,0x2900a30000056543240,0x2980a50000006533250,0x29c0000000195535600,0x2a00000000185544600,0x2a80a90000615534610,0x2ac0000000195553600,0x2b40ac0000615543610,0x2bc0ae0000305533620,0x2c00000000195536500,0x2c40000000195563500,0xd80000000185635500]
private def p18_4 : List ℕ := [0xe40000000315644500,0xec0b20000305634510,0xf40000000185653500,0xfc0b30000305643510,0x1040b40000605633520,0x2d40000000186535500,0x2d80000000316544500,0x2e00b70000306534510,0x2e40000000186553500,0x2ec0ba0000306543510,0x2f40bc0000606533520,0x2f80000000195537400,0x2fc0000000195547300,0x3040c00000605537310,0x3080000000085557200,0x3100c30000415547210,0x3180c50000505537220,0x31c0000000085566200,0x1100000000185636400,0x11c0000000185646300,0x1240c80000005636310,0x12c0000000055656200,0x1340c90000505646210,0x13c0ca00000d5636220,0x32c0000000186536400,0x3300000000186546300,0x3380cd0000006536310,0x33c0000000056556200]
private def p18_5 : List ℕ := [0x3440d00000506546210,0x34c0d200000d6536220,0x3500000000195573400,0x3540000000195574300,0x35c0d60000605573310,0x3600000000085575200,0x3680d90000415574210,0x3700db0000505573220,0x1480000000185663400,0x1540000000185664300,0x15c0dd0000005663310,0x1640000000055665200,0x16c0de0000505664210,0x1740df00000d5663220,0x3800000000186563400,0x3840000000186564300,0x38c0e20000006563310,0x3900000000056565200,0x3980e50000506564210,0x3a00e700000d6563220,0x17c0000000185735400,0x1800000000315744400,0x1840e90000305734410,0x1880000000185753400,0x18c0ea0000305743410,0x1900eb0000605733420,0x1940000000185745300,0x1980ec0000005735310]
private def p18_6 : List ℕ := [0x19c0000000185754300,0x1a00ed0000305744310,0x1a40ee0000605734320,0x1a80ef0000005753310,0x1ac0f00000605743320,0x1b00f10000605733330,0x1b40000000195755200,0x1b80f20000295745210,0x1bc0f30000215735220,0x1c00f40000295754210,0x1c40f50000695744220,0x1c80f60000195734230,0x1cc0f70000215753220,0x1d00f80000195743230,0x1d40f90000085733240,0x1dc0000000316635400,0x1e80000000f06644400,0x1f00fa0000c06634410,0x1f80000000316653400,0x2000fb0000c06643410,0x2080fc0000906633420,0x2140000000316645300,0x21c0fd0000616635310,0x2240000000316654300,0x22c0fe0000c06644310,0x2340ff0000906634320,0x23c1000000616653310,0x2441010000906643320]
private def p18_7 : List ℕ := [0x24c1020000606633330,0x2540000000186655200,0x25c1030000616645210,0x2641040000696635220,0x26c1050000616654210,0x2741060000186644220,0x27c1070000106634230,0x2841080000696653220,0x28c1090000106643230,0x29410a0000086633240,0x42c0000000187535400,0x4300000000317544400,0x43810d0000307534410,0x43c0000000187553400,0x4441100000307543410,0x44c1120000607533420,0x4500000000187545300,0x4581150000007535310,0x45c0000000187554300,0x4641180000307544310,0x46c11a0000607534320,0x47411c0000007553310,0x47c11e0000607543320,0x4841200000607533330,0x4880000000197555200,0x4901230000297545210,0x4981250000217535220,0x4a01270000297554210]
private def p18_8 : List ℕ := [0x4a81290000697544220,0x4b012b0000197534230,0x4b812d0000217553220,0x4c012f0000197543230,0x4c81310000087533240]
def v18 : Array Cell := ((p18_0++p18_1++p18_2++p18_3++p18_4++p18_5++p18_6++p18_7++p18_8).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_0 : p18_0.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_1 : p18_1.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_2 : p18_2.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_3 : p18_3.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_4 : p18_4.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_5 : p18_5.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_6 : p18_6.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_7 : p18_7.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert18_8 : p18_8.all (fun z=> rowOK e19 (1:Fin 7) 5 v19 (readCell z))=true := by decide +kernel
private theorem tests18 : v18.toList.all (rowOK e19 (1:Fin 7) 5 v19)=true := by
  simp only [v18,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert18_0,cert18_1,cert18_2,cert18_3,cert18_4,cert18_5,cert18_6,cert18_7,cert18_8,Bool.and_self]
theorem good18 : Valid e18 v18 := next _ _ _ _ _ good19 tests18
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e17 : List (Edge 7) := (1,4)::e18
private def p17_0 : List ℕ := [0x40000000a85555410,0x80010001515545420,0x100030002a05554420,0x140040002a15544430,0x1c0060001505553430,0x200070000a95543440,0x280090000315555320,0x2c00a0000305545330,0x3400c0001505554330,0x3800d0000a95544340,0x4000f0000785553340,0x440100000195543350,0x4c0120000915555230,0x500130000485545240,0x580150000785554240,0x5c0160000195544250,0x640180000185553250,0x680190000005543260,0x6c0000000185555500,0x7001b0000795545510,0x7801d0000a85554510,0x7c01e0001515544520,0x840200000315553520,0x880210000305543530,0x8c0000000185556400,0x900230000795546410,0x980250000495556310,0x9c0260000905546320]
private def p17_1 : List ℕ := [0xa40280000a95556220,0xa80290000a85546230,0x185565400,0xc02b0000a85564410,0x1802c0000315563420,0x2402d0000495565310,0x3002e0000315564320,0x3c02f0000915563330,0x480300000205565220,0x540310000385564230,0x600320000295563240,0xcc0000000315655400,0xd00330000605645410,0xd80350001515654410,0xdc0360000a85644420,0xe40380001095653420,0xe80390000785643430,0xf003b0000185655310,0xf403c0000305645320,0xfc03e0001095654320,0x10003f0000785644330,0x1080410000c15653330,0x10c0420000485643340,0x1140440000745655220,0x11804500003d5645230,0x12004700005d5654230,0x12404800001d5644240,0x12c04a00003d5653240]
private def p17_2 : List ℕ := [0x13004b0000045643250,0x1340000000316555400,0x13804d0000606545410,0x14004f0001516554410,0x1440500000a86544420,0x14c0520001096553420,0x1500530000786543430,0x1580550000186555310,0x15c0560000306545320,0x1640580001096554320,0x1680590000786544330,0x17005b0000c16553330,0x17405c0000486543340,0x17c05e0000746555220,0x18005f00003d6545230,0x18806100005d6554230,0x18c06200001d6544240,0x19406400003d6553240,0x1980650000046543250,0x19c0000000195545600,0x1a00000000185554600,0x1a40680000795544610,0x1ac06a0000495553610,0x1b006b0000905543620,0x1b40000000195546500,0x740000000185564500,0x8006e0000495563510,0x1bc0000000185645500]
private def p17_3 : List ℕ := [0x1c00000000315654500,0x1c40700000605644510,0x1cc0720000185653510,0x1d00730000305643520,0x1d40000000186545500,0x1d80000000316554500,0x1dc0760000606544510,0x1e40780000186553510,0x1e80790000306543520,0x1ec0000000195547400,0x1f00000000195557300,0x1f407c0000785547310,0x1fc07e0000495557210,0x20007f0000905547220,0x940000000195566300,0xa00810000085566210,0x2080000000185646400,0x20c0000000185656300,0x2100830000195646310,0x2180850000545656210,0x21c08600005d5646220,0x2200000000186546400,0x2240000000186556300,0x2280890000196546310,0x23008b0000546556210,0x23408c00005d6546220,0xac0000000185574400,0xb008e0000495573410]
private def p17_4 : List ℕ := [0xb40000000195575300,0xb808f0000495574310,0xbc0900000315573320,0xc00910000085575210,0xc40920000595574220,0xc80930000415573230,0xd40000000315664400,0xe00940000185663410,0xec0000000185665300,0xf80950000185664310,0x1040960000605663320,0x1100970000045665210,0x11c0980000245664220,0x1280990000445663230,0x13c0000000316564400,0x14809a0000186563410,0x1540000000186565300,0x16009b0000186564310,0x16c09c0000606563320,0x17809d0000046565210,0x18409e0000246564220,0x19009f0000446563230,0x2800000000185745400,0x2840000000315754400,0x2880a10000605744410,0x2900a30000185753410,0x2940a40000305743420,0x2980000000185755300]
private def p17_5 : List ℕ := [0x29c0a60000195745310,0x2a40a80000185754310,0x2a80a90000305744320,0x2b00ab0000605753320,0x2b40ac0000005743330,0x2bc0ae0000115755210,0x2c00af0000085745220,0x2c80b10000415754220,0x2cc0b20000505744230,0x2d40b40000085753230,0x2d80b50000205743240,0x2dc0000000316645400,0x2e00000000f06654400,0x2e40b80000316644410,0x2ec0ba0000f06653410,0x2f00bb0000316643420,0x2f40000000316655300,0x2f80bd0000316645310,0x3000bf0000f06654310,0x3040c00000316644320,0x30c0c20000f06653320,0x3100c30000316643330,0x3180c50000796655210,0x31c0c60000096645220,0x3240c80000786654220,0x3280c90000096644230,0x3300cb0000786653230,0x3340cc0000096643240]
private def p17_6 : List ℕ := [0x3380000000187545400,0x33c0000000317554400,0x3400cf0000607544410,0x3480d10000187553410,0x34c0d20000307543420,0x3500000000187555300,0x3540d40000197545310,0x35c0d60000187554310,0x3600d70000307544320,0x3680d90000607553320,0x36c0da0000007543330,0x3740dc0000117555210,0x3780dd0000087545220,0x3800df0000417554220,0x3840e00000507544230,0x38c0e20000087553230,0x3900e30000207543240]
def v17 : Array Cell := ((p17_0++p17_1++p17_2++p17_3++p17_4++p17_5++p17_6).map readCell).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_0 : p17_0.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_1 : p17_1.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_2 : p17_2.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_3 : p17_3.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_4 : p17_4.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_5 : p17_5.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert17_6 : p17_6.all (fun z=> rowOK e18 (1:Fin 7) 4 v18 (readCell z))=true := by decide +kernel
private theorem tests17 : v17.toList.all (rowOK e18 (1:Fin 7) 4 v18)=true := by
  simp only [v17,List.toList_toArray,List.all_map,Function.comp_def,List.all_append,cert17_0,cert17_1,cert17_2,cert17_3,cert17_4,cert17_5,cert17_6,Bool.and_self]
theorem good17 : Valid e17 v17 := next _ _ _ _ _ good18 tests17
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e16 : List (Edge 7) := (1,4)::e17
def v16 : Array Cell := (#[0x40000001f95555420,0xc0020005415554430,0x140040001f95553440,0x1c0060000605555330,0x240080001f95554340,0x2c00a0000915553350,0x3400c0000d85555240,0x3c00e0000915554250,0x440100000195553260,0x4c0120000915555510,0x540140001f95554520,0x5c0160000605553530,0x640180000915556410,0x6c01a0000d85556320,0x7401c0001505556230,0x1e0000905565410,0x801f0001f85564420,0x100200001805563430,0x180210000185565320,0x200220001805564330,0x280230001085563340,0x300240000b15565230,0x380250000405564240,0x400260000405563250,0xa00270000905655410,0xa80290001f85654420,0xb002b0001805653430,0xb802d0000185655320,0xc002f0001805654330,0xc80310001085653340,0xd00330000b15655230,0xd80350000405654240,0xe00370000405653250,0xe80390000906555410,0xf003b0001f86554420,0xf803d0001806553430,0x10003f0000186555320,0x1080410001806554330,0x1100430001086553340,0x1180450000b16555230,0x1200470000406554240,0x1280490000406553250,0x12c0000000195555600,0x13404c0000915554610,0x13c04e0000d85553620,0x1400000000195556500,0x480000000185565500,0x500510000905564510,0x580520000185563520,0x14c0000000185655500,0x1540540000905654510,0x15c0560000185653520,0x1600000000186555500,0x1680590000906554510,0x17005b0000186553520,0x1740000000195557400,0x17c05e0000905557310,0x1840600000d85557220,0x600000000185566400,0x680620000315566310,0x700630000b15566220,0x1900000000185656400,0x1980650000315656310,0x1a00670000b15656220,0x1a40000000186556400,0x1ac06a0000316556310,0x1b406c0000b16556220,0x780000000185575400,0x7c06e0000905574410,0x8006f0000185573420,0x840700000315575310,0x880710000185574320,0x8c0720000615573330,0x900730000185575220,0x940740000905574230,0x980750000185573240,0x9c0000000315665400,0xa40760001215664410,0xac0770001215663420,0xb40780000005665310,0xbc0790001215664320,0xc407a0001215663330,0xcc07b0000705665220,0xd407c0000815664230,0xdc07d0000815663240,0xe40000000316565400,0xec07e0001216564410,0xf407f0001216563420,0xfc0800000006565310,0x1040810001216564320,0x10c0820001216563330,0x1140830000706565220,0x11c0840000816564230,0x1240850000816563240,0x2180000000185755400,0x2200870000905754410,0x2280890000185753420,0x23008b0000315755310,0x23808d0000185754320,0x24008f0000615753330,0x2480910000185755220,0x2500930000905754230,0x2580950000185753240,0x25c0000000316655400,0x2640980001216654410,0x26c09a0001216653420,0x27409c0000006655310,0x27c09e0001216654320,0x2840a00001216653330,0x28c0a20000706655220,0x2940a40000816654230,0x29c0a60000816653240,0x2a00000000187555400,0x2a80a90000907554410,0x2b00ab0000187553420,0x2b80ad0000317555310,0x2c00af0000187554320,0x2c80b10000617553330,0x2d00b30000187555220,0x2d80b50000907554230,0x2e00b70000187553240]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests16 : v16.toList.all (rowOK e17 (1:Fin 7) 4 v17)=true := by decide +kernel
theorem good16 : Valid e16 v16 := next _ _ _ _ _ good17 tests16
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e15 : List (Edge 7) := (1,3)::e16
def v15 : Array Cell := (#[0x40000003495555430,0x80010003485554440,0x100030002595555340,0x140040001685554350,0x1c0060001695555250,0x200070000785554260,0x280090001695555520,0x2c00a0002585554530,0xc0001695556420,0xc00d0000795556330,0x1800e0000795556240,0x4000f0001685565420,0x440100000795564430,0x4c0120001685565330,0x500130000795564340,0x580150000f05565240,0x5c0160000005564250,0x640180001685655420,0x680190000795654430,0x7001b0001685655330,0x7401c0000795654340,0x7c01e0000f05655240,0x8001f0000005654250,0x880210001686555420,0x8c0220000796554430,0x940240001686555330,0x980250000796554340,0xa00270000f06555240,0xa40280000006554250,0xac02a0000795555610,0xb002b0001685554620,0x2402d0000795556510,0xbc02e0000785565510,0xc002f0000795564520,0xc80310000785655510,0xcc0320000795654520,0xd40340000786555510,0xd80350000796554520,0x300370000795557410,0x340380000485557320,0x380390000785557230,0x3c03a0000785566410,0x4803b0000485566320,0x5403c0000005566230,0x6003d0000785656410,0x6c03e0000485656320,0x7803f0000005656230,0x840400000786556410,0x900410000486556320,0x9c0420000006556230,0x1100430000785575410,0x1140440000795574420,0x11c0460000485575320,0x1200470000795574330,0x1280490000785575230,0x12c04a0000795574240,0x13404c0000f15665410,0x13804d0000005664420,0x14004f0001215665320,0x1440500000005664330,0x14c0520000f15665230,0x1500530000005664240,0x1580550000f16565410,0x15c0560000006564420,0x1640580001216565320,0x1680590000006564330,0x17005b0000f16565230,0x17405c0000006564240,0x17c05e0000785755410,0x18005f0000795754420,0x1880610000485755320,0x18c0620000795754330,0x1940640000785755230,0x1980650000795754240,0x1a00670000f16655410,0x1a40680000006654420,0x1ac06a0001216655320,0x1b006b0000006654330,0x1b806d0000f16655230,0x1bc06e0000006654240,0x1c40700000787555410,0x1c80710000797554420,0x1d00730000487555320,0x1d40740000797554330,0x1dc0760000787555230,0x1e00770000797554240]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests15 : v15.toList.all (rowOK e16 (1:Fin 7) 3 v16)=true := by decide +kernel
theorem good15 : Valid e15 v15 := next _ _ _ _ _ good16 tests15
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e14 : List (Edge 7) := (1,3)::e15
def v14 : Array Cell := (#[0x40000006905555440,0xc0020003c05555350,0x140040001e05555260,0x1c0060003c05555530,0x80001e15556430,0x80090001e15556340,0x1000a0000f15556250,0x3000b0001e15565430,0x3800d0001e15565340,0x4000f0000f15565250,0x480110001e15655430,0x500130001e15655340,0x580150000f15655250,0x600170001e16555430,0x680190001e16555340,0x7001b0000f16555250,0x7801d0001e05555620,0x1801f0000f15556520,0x840200000f15565520,0x8c0220000f15655520,0x940240000f16555520,0x200260000f15557420,0x240270000c15557330,0x280280000f15557240,0x2c0290000f05566420,0x3402a0001205566330,0x3c02b0000f05566240,0x4402c0000f05656420,0x4c02d0001205656330,0x5402e0000f05656240,0x5c02f0000f06556420,0x640300001206556330,0x6c0310000f06556240,0xcc0320000f15575420,0xd40340000c15575330,0xdc0360000f15575240,0xe40380000f05665420,0xec03a0001205665330,0xf403c0000f05665240,0xfc03e0000f06565420,0x1040400001206565330,0x10c0420000f06565240,0x1140440000f15755420,0x11c0460000c15755330,0x1240480000f15755240,0x12c04a0000f06655420,0x13404c0001206655330,0x13c04e0000f06655240,0x1440500000f17555420,0x14c0520000c17555330,0x1540540000f17555240]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests14 : v14.toList.all (rowOK e15 (1:Fin 7) 3 v15)=true := by decide +kernel
theorem good14 : Valid e14 v14 := next _ _ _ _ _ good15 tests14
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e13 : List (Edge 7) := (1,2)::e14
def v13 : Array Cell := (#[0x40000002d15555450,0x80010001e15555360,0x30002d05555540,0x140040000005556440,0x180050000f05556350,0x200070000005565440,0x240080000f05565350,0x2c00a0000005655440,0x3000b0000f05655350,0x3800d0000006555440,0x3c00e0000f06555350,0xc0100001e05555630,0x100110000f15556530,0x1c0120000f15565530,0x280130000f15655530,0x340140000f16555530,0x580150000305557430,0x5c0160000315557340,0x640180000305566430,0x680190000315566340,0x7001b0000305656430,0x7401c0000315656340,0x7c01e0000306556430,0x8001f0000316556340,0x880210000305575430,0x8c0220000315575340,0x940240000305665430,0x980250000315665340,0xa00270000306565430,0xa40280000316565340,0xac02a0000305755430,0xb002b0000315755340,0xb802d0000306655430,0xbc02e0000316655340,0xc40300000307555430,0xc80310000317555340]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests13 : v13.toList.all (rowOK e14 (1:Fin 7) 2 v14)=true := by decide +kernel
theorem good13 : Valid e13 v13 := next _ _ _ _ _ good14 tests13
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e12 : List (Edge 7) := (1,2)::e13
def v12 : Array Cell := (#[0x40000000f05555460,0x20005a15555550,0x100030000f05556450,0x180050000f05565450,0x200070000f05655450,0x280090000f06555450,0x800b0000f05555640,0xc00c0000f05556540,0x1400d0000f05565540,0x1c00e0000f05655540,0x2400f0000f06555540,0x440100000615557440,0x4c0120000615566440,0x540140000615656440,0x5c0160000616556440,0x640180000615575440,0x6c01a0000615665440,0x7401c0000616565440,0x7c01e0000615755440,0x840200000616655440,0x8c0220000617555440]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests12 : v12.toList.all (rowOK e13 (1:Fin 7) 2 v13)=true := by decide +kernel
theorem good12 : Valid e12 v12 := next _ _ _ _ _ good13 tests12
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e11 : List (Edge 7) := (0,6)::e12
def v11 : Array Cell := (#[0xf06555460,0x40000005a16555550,0x80000000f06556450,0xc0000000f06565450,0x100000000f06655450,0x140000000f07555450,0x50000f16555451,0x180000000f06555640,0x1c0000000f06556540,0x200000000f06565540,0x240000000f06655540,0x280000000f07555540,0xa0000f16555541,0x2c0000000616557440,0x300000000616566440,0x340000000616656440,0x380000000617556440,0xe0000606556441,0x3c0000000616575440,0x400000000616665440,0x440000000617565440,0x110000606565441,0x480000000616755440,0x4c0000000617655440,0x130000606655441,0x140000607555441,0x6555442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests11 : v11.toList.all (rowOK e12 (0:Fin 7) 6 v12)=true := by decide +kernel
theorem good11 : Valid e11 v11 := next _ _ _ _ _ good12 tests11
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e10 : List (Edge 7) := (0,6)::e11
def v10 : Array Cell := (#[0xf07555460,0x40000005a17555550,0x80000000f07556450,0xc0000000f07565450,0x100000000f07655450,0x180050001e17555451,0x1c0000000f07555640,0x200000000f07556540,0x240000000f07565540,0x280000000f07655540,0x3000b0001e17555541,0x340000000617557440,0x380000000617566440,0x3c0000000617656440,0x440100000c07556441,0x480000000617575440,0x4c0000000617665440,0x540140000c07565441,0x580000000617755440,0x600170000c07655441,0x680190000617555442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests10 : v10.toList.all (rowOK e11 (0:Fin 7) 6 v11)=true := by decide +kernel
theorem good10 : Valid e10 v10 := next _ _ _ _ _ good11 tests10
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e9 : List (Edge 7) := (0,5)::e10
def v9 : Array Cell := (#[0xf07655460,0x40000005a17655550,0x80000000f07656450,0xc0000000f07665450,0x100000000f07755450,0x140040002d17655451,0x180000000f07655640,0x1c0000000f07656540,0x200000000f07665540,0x240000000f07755540,0x280090002d17655541,0x2c0000000617657440,0x300000000617666440,0x340000000617756440,0x3800d0001207656441,0x3c0000000617675440,0x400000000617765440,0x440100001207665441,0x4c0120001207755441,0x500130001217655442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests9 : v9.toList.all (rowOK e10 (0:Fin 7) 5 v10)=true := by decide +kernel
theorem good9 : Valid e9 v9 := next _ _ _ _ _ good10 tests9
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e8 : List (Edge 7) := (0,5)::e9
def v8 : Array Cell := (#[0xf07755460,0x40000005a17755550,0x80000000f07756450,0xc0000000f07765450,0x140040003c17755451,0x180000000f07755640,0x1c0000000f07756540,0x200000000f07765540,0x280090003c17755541,0x2c0000000617757440,0x300000000617766440,0x3800d0001807756441,0x3c0000000617775440,0x440100001807765441,0x4c0120002417755442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests8 : v8.toList.all (rowOK e9 (0:Fin 7) 5 v9)=true := by decide +kernel
theorem good8 : Valid e8 v8 := next _ _ _ _ _ good9 tests8
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e7 : List (Edge 7) := (0,4)::e8
def v7 : Array Cell := (#[0xf07765460,0x40000005a17765550,0x80000000f07766450,0xc0000000f07775450,0x100030004b17765451,0x140000000f07765640,0x180000000f07766540,0x1c0000000f07775540,0x200070004b17765541,0x240000000617767440,0x280000000617776440,0x2c00a0001e07766441,0x3400c0001e07775441,0x3800d0003c17765442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests7 : v7.toList.all (rowOK e8 (0:Fin 7) 4 v8)=true := by decide +kernel
theorem good7 : Valid e7 v7 := next _ _ _ _ _ good8 tests7
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e6 : List (Edge 7) := (0,4)::e7
def v6 : Array Cell := (#[0xf07775460,0x40000005a17775550,0x80000000f07776450,0x100030005a17775451,0x140000000f07775640,0x180000000f07776540,0x200070005a17775541,0x240000000617777440,0x2c00a0002407776441,0x3400c0005a17775442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests6 : v6.toList.all (rowOK e7 (0:Fin 7) 4 v7)=true := by decide +kernel
theorem good6 : Valid e6 v6 := next _ _ _ _ _ good7 tests6
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e5 : List (Edge 7) := (0,3)::e6
def v5 : Array Cell := (#[0xf07776460,0x40000005a17776550,0x80000000f07777450,0xc0020006917776451,0x100000000f07776640,0x140000000f07777540,0x180050006917776541,0x200070002a07777441,0x240080007e17776442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests5 : v5.toList.all (rowOK e6 (0:Fin 7) 3 v6)=true := by decide +kernel
theorem good5 : Valid e5 v5 := next _ _ _ _ _ good6 tests5
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e4 : List (Edge 7) := (0,3)::e5
def v4 : Array Cell := (#[0xf07777460,0x40000005a17777550,0xc0020007817777451,0x100000000f07777640,0x180050007817777541,0x20007000a817777442]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests4 : v4.toList.all (rowOK e5 (0:Fin 7) 3 v5)=true := by decide +kernel
theorem good4 : Valid e4 v4 := next _ _ _ _ _ good5 tests4
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e3 : List (Edge 7) := (0,2)::e4
def v3 : Array Cell := (#[0xf07777560,0x40000005a17777650,0x80010001e17777551,0x100030008717777641,0x140040003017777542]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests3 : v3.toList.all (rowOK e4 (0:Fin 7) 2 v4)=true := by decide +kernel
theorem good3 : Valid e3 v3 := next _ _ _ _ _ good4 tests3
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e2 : List (Edge 7) := (0,2)::e3
def v2 : Array Cell := (#[0xf07777660,0x80010003c07777651,0x100030005707777642]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests2 : v2.toList.all (rowOK e3 (0:Fin 7) 2 v3)=true := by decide +kernel
theorem good2 : Valid e2 v2 := next _ _ _ _ _ good3 tests2
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e1 : List (Edge 7) := (0,1)::e2
def v1 : Array Cell := (#[0x40000002d07777661,0x80010001b07777652]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests1 : v1.toList.all (rowOK e2 (0:Fin 7) 1 v2)=true := by decide +kernel
theorem good1 : Valid e1 v1 := next _ _ _ _ _ good2 tests1
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit.Seven
def e0 : List (Edge 7) := (0,1)::e1
def v0 : Array Cell := (#[0x40000001217777662]:Array ℕ).map readCell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tests0 : v0.toList.all (rowOK e1 (0:Fin 7) 1 v1)=true := by decide +kernel
theorem good0 : Valid e0 v0 := next _ _ _ _ _ good1 tests0
end ToroidalSide50Explicit.Seven

namespace ToroidalSide50Explicit
open MvPolynomial Finset
def edges (m q : ℕ) : List (Edge m) :=
  (List.ofFn fun i : Fin m=>(List.ofFn fun j : Fin m=>
    if i < j then List.replicate (2*q) (i,j) else []).flatten).flatten

private theorem poly_append {m : ℕ} (a b : List (Edge m)) : poly (a++b)=poly a*poly b := by
  induction a with
  | nil => simp [poly]
  | cons e a ih => rcases e with ⟨i,j⟩;simp [poly,ih,mul_assoc]
private theorem flatten {m : ℕ} (a : List (List (Edge m))) :
    poly a.flatten=(a.map poly).prod := by
  induction a with
  | nil => simp [poly]
  | cons s a ih => simp [poly_append,ih]
private theorem repeat_factor {m : ℕ} (i j : Fin m) (n : ℕ) :
    poly (List.replicate n (i,j))=((X j : MvPolynomial (Fin m) ℤ)-X i)^n := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp [List.replicate_succ,poly,ih,pow_succ']
theorem full (m q : ℕ) : poly (edges m q)=
    ∏i : Fin m,∏j∈Ioi i,((X j:MvPolynomial (Fin m) ℤ)-X i)^(2*q) := by
  unfold edges
  rw [flatten,List.map_ofFn,Fin.prod_ofFn]
  apply prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [flatten,List.map_ofFn,Fin.prod_ofFn]
  have key : Ioi i=univ.filter (fun j:Fin m=> i < j) := by ext; simp
  rw [key,Finset.prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases lt:i < j <;> simp [Function.comp_apply,lt,poly,repeat_factor]
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem packTwo (D : Fin 2 → Fin 2 → Finset (Fin 25)) (L : Fin 2 → Finset (Fin 25))
    (sz : ∀i j,i < j→(D i j).card ≤ 4) (room : ∀i,2<(L i).card) :
    ∃x : Fin 2→Fin 25,(∀i,x i∈L i) ∧ ∀i j,i < j→x j-x i∉D i j := by
  let t : Fin 2 →₀ ℕ := idx 34
  have el : edges 2 2=Two.e0 := by decide +kernel
  have hx : (poly Two.e0).coeff t=6 := by
    let c := Two.v0[0]'(by decide +kernel)
    have res:=( Two.good0 c (Array.getElem_mem (by decide +kernel : 0 < Two.v0.size)) )
    have e : c.key=34 ∧ c.value=6 := by decide +kernel
    simpa only [e.1,e.2,t] using res
  apply ToroidalSide50MixedCoeff.pack_by_coefficient (p:=5) 1 D L (fun _ _=>4) t sz
  · rw [←full 2 2,el,hx];decide
  · intro i
    have bound : ∀j:Fin 2,digit 34 j ≤ 2 := by decide +kernel
    exact lt_of_le_of_lt (bound i) (room i)

private theorem packSeven (D : Fin 7 → Fin 7 → Finset (Fin 25)) (L : Fin 7 → Finset (Fin 25))
    (sz : ∀i j,i < j→(D i j).card ≤ 2) (room : ∀i,7<(L i).card) :
    ∃x : Fin 7→Fin 25,(∀i,x i∈L i) ∧ ∀i j,i < j→x j-x i∉D i j := by
  let t : Fin 7 →₀ ℕ := idx 125269602
  have el : edges 7 1=Seven.e0 := by decide +kernel
  have hx : (poly Seven.e0).coeff t=-144 := by
    let c := Seven.v0[0]'(by decide +kernel)
    have res:=( Seven.good0 c (Array.getElem_mem (by decide +kernel : 0 < Seven.v0.size)) )
    have e : c.key=125269602 ∧ c.value=-144 := by decide +kernel
    simpa only [e.1,e.2,t] using res
  apply ToroidalSide50MixedCoeff.pack_by_coefficient (p:=5) 1 D L (fun _ _=>2) t sz
  · rw [←full 7 1,el,hx];decide
  · intro i
    have bound : ∀j:Fin 7,digit 125269602 j ≤ 7 := by decide +kernel
    exact lt_of_le_of_lt (bound i) (room i)

private theorem packFive (D : Fin 5 → Fin 5 → Finset (Fin 25)) (L : Fin 5 → Finset (Fin 25))
    (sz : ∀i j,i < j→(D i j).card ≤ 4) (room : ∀i,11<(L i).card) :
    ∃x : Fin 5→Fin 25,(∀i,x i∈L i) ∧ ∀i j,i < j→x j-x i∉D i j := by
  let t : Fin 5 →₀ ℕ := idx 768880
  have el : edges 5 2=Five.e0 := by decide +kernel
  have hx : (poly Five.e0).coeff t=-1152 := by
    let c := Five.v0[0]'(by decide +kernel)
    have res:=( Five.good0 c (Array.getElem_mem (by decide +kernel : 0 < Five.v0.size)) )
    have e : c.key=768880 ∧ c.value=-1152 := by decide +kernel
    simpa only [e.1,e.2,t] using res
  apply ToroidalSide50MixedCoeff.pack_by_coefficient (p:=5) 1 D L (fun _ _=>4) t sz
  · rw [←full 5 2,el,hx];decide
  · intro i
    have bound : ∀j:Fin 5,digit 768880 j ≤ 11 := by decide +kernel
    exact lt_of_le_of_lt (bound i) (room i)

theorem batch (m : ℕ) (D : Fin m → Fin m → Finset (Fin 25)) (L : Fin m → Finset (Fin 25))
    (cases : (m=2 ∧ (∀i j,i < j→(D i j).card ≤ 4) ∧ (∀i,2<(L i).card)) ∨
        (m=7 ∧ (∀i j,i < j→(D i j).card ≤ 2) ∧ (∀i,7<(L i).card)) ∨
        (m=5 ∧ (∀i j,i < j→(D i j).card ≤ 4) ∧ (∀i,11<(L i).card))) :
    ∃x : Fin m→Fin 25,(∀i,x i∈L i) ∧ ∀i j,i < j→x j-x i∉D i j := by
  rcases cases with ⟨rfl,small,lists⟩|⟨rfl,small,lists⟩|⟨rfl,small,lists⟩
  · exact packTwo _ _ small lists
  · exact packSeven _ _ small lists
  · exact packFive _ _ small lists
end ToroidalSide50Explicit

namespace ToroidalSide50Parity
theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 2 (R i)))))
    (ok : run 2 (List.replicate 2 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 2 R (batch_of ToroidalSide50Explicit.batch R) ids nd moves shapes ok
theorem place (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3)
    (cert : ∃moves, (inventory moves).Perm (ordered P.card T.card (pureCount R P) (pureCount R T)) ∧
      run 2 [0,0] moves=true) : ToroidalLinkedPairs.joint R (P∪T) :=
  place_of ToroidalSide50Explicit.batch R P T dis pairs triples cert
end ToroidalSide50Parity

namespace ToroidalSide50Parity
private def table3 : List (List (List Move)) := [
 [[([1,1],4),([1,2],3),([1,1],7)],[([1,1],4),([0,3],1),([1,2],2),([1,1],7)],[([1,1],4),([0,3],2),([1,2],1),([1,1],7)],[([1,1],4),([0,3],3),([1,1],7)]],
 [[([0,2],1),([1,1],3),([1,2],3),([1,1],7)],[([0,2],1),([1,1],3),([0,3],1),([1,2],2),([1,1],7)],[([0,2],1),([1,1],3),([0,3],2),([2,1],1),([1,1],7)],[([0,2],1),([1,1],3),([0,3],2),([3,0],1),([1,1],7)]],
 [[([0,2],2),([1,1],2),([1,2],3),([1,1],7)],[([0,2],2),([1,1],2),([0,3],1),([1,2],1),([2,1],1),([1,1],7)],[([0,2],2),([1,1],2),([0,3],2),([2,1],1),([1,1],7)],[([0,2],2),([1,1],2),([0,3],2),([3,0],1),([1,1],7)]],
 [[([0,2],3),([1,1],1),([1,2],2),([2,1],1),([1,1],7)],[([0,2],3),([1,1],1),([0,3],1),([1,2],1),([2,1],1),([1,1],7)],[([0,2],3),([1,1],1),([0,3],1),([3,0],1),([1,2],1),([1,1],7)],[([0,2],3),([1,1],1),([0,3],1),([3,0],2),([1,1],7)]],
 [[([0,2],4),([1,2],2),([2,1],1),([1,1],7)],[([0,2],4),([0,3],1),([1,2],1),([2,1],1),([1,1],7)],[([0,2],4),([0,3],1),([3,0],1),([2,1],1),([1,1],7)],[([0,2],4),([0,3],1),([3,0],2),([1,1],7)]],
 [[([0,2],4),([1,1],2),([1,2],1),([2,1],2),([1,1],4),([2,0],1)],[([0,2],4),([1,1],2),([1,2],1),([3,0],1),([2,1],1),([1,1],4),([2,0],1)],[([0,2],4),([0,3],1),([0,2],1),([1,1],3),([2,1],1),([1,1],3),([3,0],1)],[([0,2],4),([0,3],1),([0,2],1),([1,1],5),([1,1],1),([3,0],2)]],
 [[([0,2],5),([1,1],1),([1,2],1),([2,1],2),([1,1],4),([2,0],1)],[([0,2],5),([0,2],1),([1,2],1),([1,1],2),([2,1],1),([1,1],3),([3,0],1)],[([0,2],5),([0,2],1),([1,2],1),([1,1],4),([1,1],1),([3,0],2)],[([0,2],4),([0,3],1),([0,2],2),([1,1],4),([1,1],1),([3,0],2)]],
 [[([0,2],5),([0,2],1),([1,2],1),([2,1],2),([1,1],4),([2,0],1)],[([0,2],5),([0,2],2),([1,1],1),([2,1],2),([1,1],3),([3,0],1)],[([0,2],5),([0,2],2),([1,1],3),([2,1],1),([1,1],1),([3,0],2)],[([0,2],5),([0,2],2),([1,1],4),([3,0],3)]],
 [[([0,2],5),([0,2],1),([1,2],1),([1,1],1),([2,1],2),([1,1],2),([2,0],2)],[([0,2],5),([0,2],2),([1,1],1),([2,1],2),([1,1],2),([3,0],1),([2,0],1)],[([0,2],5),([0,2],2),([1,1],3),([2,1],1),([3,0],2),([2,0],1)],[([0,2],5),([0,2],2),([1,1],3),([3,0],3),([2,0],1)]],
 [[([0,2],5),([0,2],2),([2,1],3),([1,1],2),([2,0],2)],[([0,2],5),([0,2],2),([2,0],1),([2,1],2),([1,1],2),([3,0],1),([2,0],1)],[([0,2],5),([0,2],2),([2,0],1),([1,1],2),([2,1],1),([3,0],2),([2,0],1)],[([0,2],5),([0,2],2),([1,1],2),([3,0],3),([2,0],2)]],
 [[([0,2],5),([0,2],2),([2,1],3),([1,1],1),([2,0],3)],[([0,2],5),([0,2],2),([2,0],1),([2,1],2),([1,1],1),([3,0],1),([2,0],2)],[([0,2],5),([0,2],2),([2,0],1),([1,1],1),([2,1],1),([3,0],2),([2,0],2)],[([0,2],4),([2,0],2),([0,3],1),([0,2],2),([1,1],1),([3,0],2),([2,0],2)]],
 [[([0,2],5),([0,2],2),([2,1],3),([2,0],3),([2,0],1)],[([0,2],5),([0,2],2),([2,0],1),([2,1],2),([2,0],1),([3,0],1),([2,0],2)],[([0,2],4),([2,0],2),([0,3],1),([0,2],2),([2,1],1),([2,0],1),([3,0],1),([2,0],2)],[([0,2],4),([0,3],1),([0,2],2),([3,0],2),([2,0],5)]]]
private def plans3 (a b : ℕ) := (table3.getD a []).getD b []
def good3 (a : Fin 12) (b : Fin 4) : Prop := True
private instance (a : Fin 12) (b : Fin 4) : Decidable (good3 a b) := isTrue trivial
private theorem table_ok3 : ∀(a : Fin 12)(b : Fin 4),good3 a b→
  ((inventory (plans3 a.val b.val)).Perm (ordered 11 3 a.val b.val)) ∧ run 2 [0,0] (plans3 a.val b.val)=true := by decide +kernel
theorem place3 (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pc : P.card=11) (tc : T.card=3) (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  apply place R P T dis pairs triples
  let a : Fin 12 := ⟨pureCount R P,by have h:=pureCount_le R P;omega⟩
  let b : Fin 4 := ⟨pureCount R T,by have h:=pureCount_le R T;omega⟩
  refine ⟨plans3 a.val b.val,?_,?_⟩
  · simpa only [pc,tc] using (table_ok3 a b trivial).1
  · exact (table_ok3 a b trivial).2
end ToroidalSide50Parity

namespace ToroidalSide50Parity
private def table4 : List (List (List Move)) := [
 [[([1,1],2),([1,2],4),([1,1],7)],[([1,1],2),([0,3],1),([1,2],3),([1,1],7)],[([1,1],2),([0,3],2),([1,2],2),([1,1],7)],[([1,1],2),([0,3],3),([1,2],1),([1,1],7)],[([1,1],2),([0,3],4),([1,1],7)]],
 [[([0,2],1),([1,1],1),([1,2],4),([1,1],7)],[([0,2],1),([1,1],1),([0,3],1),([1,2],3),([1,1],7)],[([0,2],1),([1,1],1),([0,3],2),([1,2],2),([1,1],7)],[([0,2],1),([1,1],1),([0,3],3),([2,1],1),([1,1],7)],[([0,2],1),([1,1],2),([0,3],3),([1,1],4),([1,1],2),([3,0],1)]],
 [[([0,2],2),([1,2],4),([1,1],7)],[([0,2],2),([0,3],1),([1,2],3),([1,1],7)],[([0,2],2),([0,3],2),([1,2],1),([2,1],1),([1,1],7)],[([0,2],2),([1,1],1),([0,3],2),([1,2],1),([1,1],4),([1,1],2),([3,0],1)],[([0,2],2),([0,3],3),([1,1],7),([3,0],1)]],
 [[([0,2],2),([1,1],2),([1,2],3),([2,1],1),([1,1],4),([2,0],1)],[([0,2],2),([1,1],2),([0,3],1),([1,2],1),([2,1],2),([1,1],4),([2,0],1)],[([0,2],3),([0,3],1),([1,2],2),([1,1],4),([1,1],2),([3,0],1)],[([0,2],3),([0,3],2),([1,1],4),([2,1],1),([1,1],2),([3,0],1)],[([0,2],3),([0,3],2),([1,1],5),([1,1],1),([3,0],2)]],
 [[([0,2],3),([1,1],1),([1,2],2),([2,1],2),([1,1],4),([2,0],1)],[([0,2],3),([1,1],2),([0,3],1),([1,2],1),([2,1],2),([1,1],3),([2,0],1)],[([0,2],4),([0,3],1),([1,2],1),([1,1],3),([2,1],1),([1,1],2),([3,0],1)],[([0,2],4),([0,3],1),([1,2],1),([1,1],4),([1,1],1),([3,0],2)],[([0,2],3),([1,1],2),([3,0],4),([1,1],3),([0,2],1)]],
 [[([0,2],4),([1,1],1),([1,2],2),([2,1],2),([1,1],3),([2,0],1)],[([0,2],4),([1,1],1),([1,2],2),([1,1],1),([2,1],1),([1,1],2),([3,0],1),([2,0],1)],[([0,2],4),([1,1],1),([1,2],2),([1,1],3),([3,0],2),([2,0],1)],[([0,2],4),([0,3],1),([0,2],1),([1,1],3),([2,1],1),([1,1],1),([3,0],2)],[([0,2],4),([1,1],1),([3,0],4),([1,1],3),([0,2],1)]],
 [[([0,2],5),([1,2],1),([2,1],3),([1,1],3),([2,0],1)],[([0,2],5),([0,2],1),([1,2],1),([1,1],1),([2,1],2),([1,1],2),([3,0],1)],[([0,2],5),([0,2],1),([1,2],1),([1,1],2),([2,1],1),([1,1],1),([3,0],2)],[([0,2],5),([0,2],1),([1,2],1),([1,1],3),([3,0],3)],[([0,2],5),([0,2],1),([1,1],3),([3,0],4)]],
 [[([0,2],5),([1,2],1),([2,1],3),([1,1],2),([2,0],2)],[([0,2],5),([0,2],2),([2,1],3),([1,1],2),([3,0],1)],[([0,2],5),([0,2],2),([1,1],1),([2,1],2),([1,1],1),([3,0],2)],[([0,2],5),([0,2],2),([1,1],2),([2,1],1),([3,0],3)],[([0,2],5),([0,2],2),([1,1],2),([3,0],4)]],
 [[([0,2],5),([1,2],1),([2,1],3),([2,0],1),([1,1],1),([2,0],2)],[([0,2],5),([0,2],2),([2,1],3),([1,1],1),([3,0],1),([2,0],1)],[([0,2],5),([0,2],2),([1,1],1),([2,1],2),([3,0],2),([2,0],1)],[([0,2],5),([0,2],2),([1,1],1),([3,0],1),([2,1],1),([3,0],2),([2,0],1)],[([0,2],5),([0,2],2),([2,0],1),([1,1],1),([3,0],4)]],
 [[([0,2],5),([1,2],1),([2,1],3),([2,0],2),([2,0],2)],[([0,2],5),([0,2],2),([2,1],3),([2,0],1),([3,0],1),([2,0],1)],[([0,2],5),([0,2],2),([2,0],1),([2,1],2),([3,0],2),([2,0],1)],[([0,2],5),([0,2],2),([3,0],1),([2,1],1),([3,0],2),([2,0],2)],[([0,2],4),([2,0],1),([0,3],1),([0,2],2),([3,0],3),([2,0],2)]]]
private def plans4 (a b : ℕ) := (table4.getD a []).getD b []
def good4 (a : Fin 10) (b : Fin 5) : Prop := True
private instance (a : Fin 10) (b : Fin 5) : Decidable (good4 a b) := isTrue trivial
private theorem table_ok4 : ∀(a : Fin 10)(b : Fin 5),good4 a b→
  ((inventory (plans4 a.val b.val)).Perm (ordered 9 4 a.val b.val)) ∧ run 2 [0,0] (plans4 a.val b.val)=true := by decide +kernel
theorem place4 (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pc : P.card=9) (tc : T.card=4) (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  apply place R P T dis pairs triples
  let a : Fin 10 := ⟨pureCount R P,by have h:=pureCount_le R P;omega⟩
  let b : Fin 5 := ⟨pureCount R T,by have h:=pureCount_le R T;omega⟩
  refine ⟨plans4 a.val b.val,?_,?_⟩
  · simpa only [pc,tc] using (table_ok4 a b trivial).1
  · exact (table_ok4 a b trivial).2
end ToroidalSide50Parity

namespace ToroidalSide50Parity
private def table5 : List (List (List Move)) := [
 [[([1,1],2),([1,2],4),([2,1],1),([1,1],1),([1,1],4)],[([1,1],3),([1,2],4),([3,0],1),([1,1],4)],[([1,1],3),([0,3],2),([1,2],1),([2,1],2),([1,1],4)],[([1,1],3),([0,3],3),([2,1],2),([1,1],4)],[([1,1],3),([0,3],4),([2,1],1),([1,1],4)],[([1,1],3),([0,3],4),([1,1],4),([3,0],1)]],
 [[([0,2],1),([1,1],1),([1,2],4),([1,1],1),([2,1],1),([1,1],4)],[([0,2],1),([1,1],2),([0,3],1),([1,2],2),([2,1],2),([1,1],4)],[([0,2],1),([1,1],2),([0,3],2),([1,2],1),([2,1],2),([1,1],4)],[([0,2],1),([1,1],2),([0,3],3),([2,1],2),([1,1],4)],[([0,2],1),([1,1],2),([0,3],3),([1,1],2),([2,1],1),([1,1],2),([3,0],1)],[([0,2],1),([1,1],3),([3,0],4),([1,1],3),([0,3],1)]],
 [[([0,2],2),([1,1],1),([1,2],3),([2,1],2),([1,1],4)],[([0,2],2),([1,1],1),([0,3],1),([1,2],2),([2,1],2),([1,1],4)],[([0,2],2),([1,1],1),([0,3],2),([1,2],1),([2,1],2),([1,1],4)],[([0,2],2),([1,1],1),([0,3],2),([3,0],1),([2,1],2),([1,1],4)],[([0,2],2),([1,1],1),([0,3],2),([3,0],1),([2,1],1),([3,0],1),([1,1],4)],[([0,2],2),([1,1],1),([0,3],2),([3,0],3),([1,1],4)]],
 [[([0,2],3),([1,2],3),([2,1],2),([1,1],4)],[([0,2],3),([0,3],1),([1,2],2),([2,1],2),([1,1],4)],[([0,2],3),([0,3],2),([1,2],1),([2,1],2),([1,1],4)],[([0,2],3),([0,3],2),([1,1],2),([2,1],2),([1,1],2),([3,0],1)],[([0,2],3),([0,3],2),([1,1],4),([2,1],1),([3,0],2)],[([0,2],3),([0,3],2),([1,1],4),([3,0],3)]],
 [[([0,2],3),([1,2],3),([2,1],2),([1,1],3),([2,0],1)],[([0,2],3),([1,1],1),([1,2],2),([2,1],2),([3,0],1),([1,1],2),([2,0],1)],[([0,2],4),([0,3],1),([1,2],1),([1,1],1),([2,1],2),([1,1],2),([3,0],1)],[([0,2],4),([0,3],1),([1,2],1),([1,1],3),([2,1],1),([3,0],2)],[([0,2],4),([0,3],1),([1,2],1),([1,1],3),([3,0],3)],[([0,2],4),([0,3],1),([1,1],3),([3,0],4)]],
 [[([0,2],3),([1,2],3),([2,1],2),([2,0],1),([1,1],2),([2,0],1)],[([0,2],4),([1,1],1),([1,2],2),([2,1],2),([1,1],1),([3,0],1),([2,0],1)],[([0,2],4),([1,1],1),([1,2],2),([1,1],1),([2,1],1),([3,0],2),([2,0],1)],[([0,2],4),([0,3],1),([0,2],1),([1,1],2),([2,1],2),([3,0],2)],[([0,2],5),([1,1],1),([1,2],1),([1,1],1),([3,0],4)],[([0,2],4),([0,3],1),([0,2],1),([1,1],2),([3,0],4)]],
 [[([0,2],3),([1,2],3),([2,1],2),([2,0],1),([1,1],1),([2,0],2)],[([0,2],5),([1,2],1),([2,1],3),([1,1],1),([3,0],1),([2,0],1)],[([0,2],5),([0,2],1),([1,2],1),([1,1],1),([2,1],2),([3,0],2)],[([0,2],5),([0,2],1),([1,2],1),([1,1],1),([2,1],1),([3,0],3)],[([0,2],5),([0,2],1),([1,1],1),([2,1],1),([3,0],4)],[([0,2],4),([2,0],1),([0,3],1),([0,2],1),([1,1],1),([3,0],4)]],
 [[([0,2],3),([1,2],3),([2,1],2),([2,0],2),([2,0],2)],[([0,2],5),([1,2],1),([2,1],3),([3,0],1),([2,0],2)],[([0,2],5),([0,2],2),([2,1],3),([3,0],2)],[([0,2],5),([0,2],2),([2,1],2),([3,0],3)],[([0,2],5),([0,2],2),([2,1],1),([3,0],4)],[([0,2],5),([0,2],2),([3,0],1),([3,0],4)]]]
private def plans5 (a b : ℕ) := (table5.getD a []).getD b []
def good5 (a : Fin 8) (b : Fin 6) : Prop := True
private instance (a : Fin 8) (b : Fin 6) : Decidable (good5 a b) := isTrue trivial
private theorem table_ok5 : ∀(a : Fin 8)(b : Fin 6),good5 a b→
  ((inventory (plans5 a.val b.val)).Perm (ordered 7 5 a.val b.val)) ∧ run 2 [0,0] (plans5 a.val b.val)=true := by decide +kernel
theorem place5 (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pc : P.card=7) (tc : T.card=5) (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  apply place R P T dis pairs triples
  let a : Fin 8 := ⟨pureCount R P,by have h:=pureCount_le R P;omega⟩
  let b : Fin 6 := ⟨pureCount R T,by have h:=pureCount_le R T;omega⟩
  refine ⟨plans5 a.val b.val,?_,?_⟩
  · simpa only [pc,tc] using (table_ok5 a b trivial).1
  · exact (table_ok5 a b trivial).2
end ToroidalSide50Parity

namespace ToroidalSide50Parity
private def table6 : List (List (List Move)) := [
 [[([1,1],1),([1,2],4),([1,2],1),([2,1],1),([1,1],4)],[([1,1],2),([1,2],4),([2,1],1),([3,0],1),([1,1],3)],[([1,1],2),([0,3],1),([1,2],3),([2,1],1),([3,0],1),([1,1],3)],[([1,1],2),([0,3],3),([1,2],1),([2,1],2),([1,1],3)],[([1,1],2),([0,3],4),([2,1],2),([1,1],3)],[([1,1],3),([0,3],4),([1,1],1),([2,1],1),([1,1],1),([3,0],1)],[([1,1],3),([0,3],4),([1,1],2),([3,0],2)]],
 [[([0,2],1),([1,2],4),([1,2],1),([2,1],1),([1,1],4)],[([0,2],1),([1,1],1),([1,2],4),([2,1],1),([3,0],1),([1,1],3)],[([0,2],1),([1,1],1),([0,3],2),([1,2],2),([2,1],2),([1,1],3)],[([0,2],1),([1,1],1),([0,3],3),([2,1],3),([1,1],3)],[([0,2],1),([1,1],2),([0,3],3),([2,1],2),([1,1],2),([3,0],1)],[([0,2],1),([1,1],2),([0,3],3),([1,1],2),([2,1],1),([3,0],2)],[([0,2],1),([1,1],3),([3,0],4),([1,1],1),([0,3],2)]],
 [[([0,2],1),([1,2],4),([1,2],1),([0,2],1),([2,1],1),([1,1],3)],[([0,2],2),([0,3],1),([1,2],3),([2,1],2),([1,1],3)],[([0,2],2),([0,3],2),([1,2],1),([2,1],3),([1,1],3)],[([0,2],2),([1,1],1),([0,3],2),([1,2],1),([2,1],2),([1,1],2),([3,0],1)],[([0,2],2),([1,1],1),([0,3],2),([1,2],1),([1,1],2),([2,1],1),([3,0],2)],[([0,2],2),([1,1],1),([0,3],2),([1,2],1),([1,1],2),([3,0],3)],[([0,2],2),([1,1],2),([0,3],2),([1,1],1),([3,0],4)]],
 [[([0,2],1),([1,2],4),([1,2],1),([0,2],1),([2,1],1),([1,1],2),([2,0],1)],[([0,2],2),([1,1],1),([1,2],3),([2,1],2),([3,0],1),([1,1],1),([2,0],1)],[([0,2],3),([0,3],1),([1,2],2),([2,1],2),([1,1],2),([3,0],1)],[([0,2],3),([0,3],2),([1,2],1),([1,1],1),([2,1],2),([1,1],1),([3,0],1)],[([0,2],3),([0,3],2),([1,1],2),([2,1],2),([3,0],2)],[([0,2],3),([1,1],2),([0,3],1),([1,2],1),([3,0],4)],[([0,2],3),([0,3],2),([1,1],2),([3,0],4)]],
 [[([0,2],1),([1,2],4),([1,2],1),([0,2],1),([2,1],1),([2,0],1),([1,1],1),([2,0],1)],[([0,2],3),([1,2],3),([2,1],2),([1,1],1),([3,0],1),([2,0],1)],[([0,2],3),([0,3],1),([1,2],2),([2,1],2),([1,1],1),([3,0],1),([2,0],1)],[([0,2],4),([0,3],1),([1,2],1),([1,1],1),([2,1],2),([3,0],2)],[([0,2],4),([1,1],1),([1,2],2),([3,0],4)],[([0,2],4),([0,3],1),([1,1],1),([2,1],1),([3,0],4)],[([0,2],3),([2,0],1),([0,3],2),([1,1],1),([3,0],4)]],
 [[([0,2],1),([1,2],4),([1,2],1),([0,2],1),([2,1],1),([2,0],3)],[([0,2],3),([1,2],3),([2,1],2),([3,0],1),([2,0],2)],[([0,2],4),([1,2],2),([0,2],1),([2,1],2),([3,0],2)],[([0,2],4),([0,3],1),([0,2],1),([2,1],3),([3,0],2)],[([0,2],5),([1,2],1),([2,1],1),([3,0],4)],[([0,2],4),([2,0],1),([0,3],1),([1,2],1),([3,0],4)],[([0,2],4),([0,3],1),([0,2],1),([3,0],1),([3,0],4)]]]
private def plans6 (a b : ℕ) := (table6.getD a []).getD b []
def good6 (a : Fin 6) (b : Fin 7) : Prop := True
private instance (a : Fin 6) (b : Fin 7) : Decidable (good6 a b) := isTrue trivial
private theorem table_ok6 : ∀(a : Fin 6)(b : Fin 7),good6 a b→
  ((inventory (plans6 a.val b.val)).Perm (ordered 5 6 a.val b.val)) ∧ run 2 [0,0] (plans6 a.val b.val)=true := by decide +kernel
theorem place6 (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T)
    (pc : P.card=5) (tc : T.card=6) (pairs : ∀i∈P,(R i).card=2) (triples : ∀i∈T,(R i).card=3) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  apply place R P T dis pairs triples
  let a : Fin 6 := ⟨pureCount R P,by have h:=pureCount_le R P;omega⟩
  let b : Fin 7 := ⟨pureCount R T,by have h:=pureCount_le R T;omega⟩
  refine ⟨plans6 a.val b.val,?_,?_⟩
  · simpa only [pc,tc] using (table_ok6 a b trivial).1
  · exact (table_ok6 a b trivial).2
end ToroidalSide50Parity

namespace ToroidalSide50MixedEscape
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
open scoped Pointwise
abbrev K := Fin 50

/-- A finite set fixed by a translation has cardinality annihilating that translation. -/
theorem boundary {S : Finset K} {d : K} (nz : S.card • d≠0) :
    ∃x∈S,x+d∉S := by
  by_contra! stable
  have sub : shift S d⊆S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact stable x hx
  have eq : shift S d=S := eq_of_subset_of_card_le sub (by simp [shift])
  have h := congrArg (fun T : Finset K=>∑x∈T,x) eq
  change (∑x∈S.map (Equiv.addRight d).toEmbedding,x)=∑x∈S,x at h
  rw [Finset.sum_map] at h
  change (∑x∈S,(x+d))=(∑x∈S,x) at h
  rw [sum_add_distrib,sum_const] at h
  exact nz (add_left_cancel (b:=S.card • d) (c:=0) (h.trans (add_zero _).symm))

/-- A fixed translation of U is annihilated by its cardinality. If V
contains more elements than this torsion subgroup, some difference in V
moves U. Dyson's transform then enlarges the first set. -/
private theorem sum_escape (U V D : Finset K) (vne : V.Nonempty)
    (room : ∀ n,U.card ≤ n → n ≤ D.card →
      (univ.filter (fun d:K=> n • d=0)).card+n < U.card+V.card) :
    ¬ U+V⊆D := by
  classical
  intro stuck
  have upper : U.card ≤ D.card := (Finset.card_le_card_add_right vne).trans (card_le_card stuck)
  obtain ⟨a,ha⟩ := vne
  have small := room _ le_rfl upper
  obtain ⟨b,hb,esc⟩ : ∃b∈V,U.card • (b-a)≠0 := by
    by_contra! uniform
    have bound : V.card ≤ (univ.filter (fun d:K=> U.card • d=0)).card := by
      apply card_le_card_of_injOn (fun b:K=> b-a) _ (fun i _ j _ eq=> sub_left_inj.mp eq)
      exact fun b hb=> mem_filter.mpr ⟨mem_univ _,uniform b hb⟩
    omega
  obtain ⟨x,hx,out⟩ := boundary (S:=U) esc
  let e := x-a
  let P := Finset.addDysonETransform e (U,V)
  have hiA : e+b∈e +ᵥ V := by exact (Finset.vadd_mem_vadd_finset_iff e).mpr hb
  have fresh : e+b∉U := by convert out using 1 <;> dsimp [e] <;> abel
  have more : U.card < P.1.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left,fun eq=> fresh (eq.symm ▸ (mem_union_right _ hiA))⟩)
  have hit : a∈P.2 := by
    apply mem_inter.mpr
    refine ⟨ha,?_⟩
    have z : -e+x∈(-e) +ᵥ U := (Finset.vadd_mem_vadd_finset_iff (-e)).mpr hx
    convert z using 1 <;> dsimp [e] <;> abel
  have card : P.1.card+P.2.card=U.card+V.card := Finset.addDysonETransform.card e (U,V)
  exact sum_escape P.1 P.2 D ⟨a,hit⟩
    (fun n lo hi=>(room n (more.le.trans lo) hi).trans_eq card.symm) ((Finset.addDysonETransform.subset e (U,V)).trans stuck)
termination_by 50-U.card
decreasing_by
  change 50-P.1.card<50-U.card
  have c : P.1.card ≤ 50 := by simpa using Finset.card_le_univ P.1
  omega

private theorem torsion : ∀ n:Fin 10,
    (univ.filter (fun d:K=> n.val • d=0)).card = [50,1,2,1,2,5,2,1,2,1].getD n.val 0 := by decide +kernel

/-- Every two six-element lists contain a difference outside nine forbidden
values. Two four-element lists suffice to escape four forbidden values. -/
theorem escape_two (P Q D : Finset K)
    (sizes : (6 ≤ P.card ∧ 6 ≤ Q.card ∧ D.card ≤ 9) ∨
             (4 ≤ P.card ∧ 4 ≤ Q.card ∧ D.card ≤ 4)) :
    ∃u∈P,∃v∈Q,u-v∉D := by
  classical
  by_contra! stuck
  have sub : P+(-Q) ⊆ D := by
    intro x hx
    obtain ⟨u,hu,z,hz,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_neg.mp hz
    simpa [sub_eq_add_neg] using stuck u hu v hv
  have cardQ : (-Q).card=Q.card := Finset.card_neg _
  have avail : 0 < Q.card := by rcases sizes with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  apply sum_escape P (-Q) D (card_pos.mp (by omega)) _ sub
  intro n lo hi
  have lt : n<10 := by rcases sizes with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  have h:=torsion ⟨n,lt⟩
  change (univ.filter (fun d:K=> n • d=0)).card=_ at h
  rw [h,cardQ]
  rcases sizes with ⟨a,b,c⟩|⟨a,b,c⟩
  · have low : 6 ≤ n := by omega
    interval_cases n <;> norm_num <;> omega
  · have eq : n=4 := by omega
    subst n;norm_num <;> omega

end ToroidalSide50MixedEscape

namespace ToroidalSide50MixedBuild
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalLinkedPairs
abbrev K := Fin 50
variable {I : Type*} [DecidableEq I]
def Built (R : I→Finset K) (s : Finset I) (F : Finset K) : Prop :=
  ∃h : I→K, (∀i∈s, shift (R i) (h i) ⊆ F) ∧
    ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))
theorem one (R : I→Finset K) (i : I) : Built R {i} (R i) := by
  have z : shift (R i) 0=R i := by
    ext x
    constructor
    · intro hx; obtain ⟨y,hy,eq⟩:=mem_map.mp hx;change y+0=x at eq;simpa [←eq] using hy
    · intro hx;exact mem_map.mpr ⟨x,hx,add_zero x⟩
  exact ⟨fun _=>0,by simpa using z.le,by simp⟩
theorem move {R : I→Finset K} {s F} (H : Built R s F) (u : K) : Built R s (shift F u) := by
  obtain ⟨h,sub,apart⟩ := H
  refine ⟨fun i=> h i+u,?_,?_⟩
  · intro i hi
    rw [←shift_twice]
    intro x hx
    obtain ⟨a,ha,eq⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨a,sub i hi ha,eq⟩
  · intro i hi j hj ne
    rw [←shift_twice,←shift_twice (R j)]
    exact (disjoint_map _).mpr (apart i hi j hj ne)
theorem join {R : I→Finset K} {s t F U} (P : Built R s F) (Q : Built R t U)
    (away : Disjoint F U) : Built R (s∪t) (F∪U) := by
  obtain ⟨h,sub,apart⟩ := P
  obtain ⟨g,sub',apart'⟩ := Q
  refine ⟨fun i=> if i∈s then h i else g i,?_,?_⟩
  · intro i hi
    change shift (R i) (if i∈s then h i else g i) ⊆ F∪U
    split_ifs with hs
    · exact (sub i hs).trans subset_union_left
    · exact (sub' i ((mem_union.mp hi).resolve_left hs)).trans subset_union_right
  · intro i hi j hj ne
    by_cases a : i∈s <;> by_cases b : j∈s <;> simp only [a,b,if_pos,if_true,if_false] 
    · exact apart i a j b ne
    · exact away.mono (sub i a) (sub' j ((mem_union.mp hj).resolve_left b))
    · exact away.symm.mono (sub' i ((mem_union.mp hi).resolve_left a)) (sub j b)
    · exact apart' i ((mem_union.mp hi).resolve_left a) j ((mem_union.mp hj).resolve_left b) ne
theorem two_moves (F A B : Finset K)
    (sizes : ( (diff F A).card ≤ 44 ∧ (diff F B).card ≤ 44 ∧ (diff B A).card ≤ 9 ) ∨
             ( (diff F A).card ≤ 46 ∧ (diff F B).card ≤ 46 ∧ (diff B A).card ≤ 4 )) :
    ∃u v, Disjoint F (shift A u) ∧ Disjoint F (shift B v) ∧ Disjoint (shift A u) (shift B v) := by
  let P := (diff F A)ᶜ
  let Q := (diff F B)ᶜ
  have szP : P.card=50-(diff F A).card := by simp [P,card_compl]
  have szQ : Q.card=50-(diff F B).card := by simp [Q,card_compl]
  obtain ⟨u,hu,v,hv,good⟩ := ToroidalSide50MixedEscape.escape_two P Q (diff B A) (by
    rcases sizes with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨by omega,by omega,c⟩
    · exact Or.inr ⟨by omega,by omega,c⟩)
  refine ⟨u,v,avoid (mem_compl.mp hu),avoid (mem_compl.mp hv),disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨a,ha,eq⟩ := mem_map.mp hx
  obtain ⟨b,hb,eq'⟩ := mem_map.mp hy
  change a+u=x at eq
  change b+v=x at eq'
  apply good (member.mpr ⟨b,hb,a,ha,?_⟩)
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using eq'.trans eq.symm
theorem add_two {R : I→Finset K} {s F} (P : Built R s F) (i j : I)
    (poss : ∃u v,Disjoint F (shift (R i) u) ∧ Disjoint F (shift (R j) v) ∧
      Disjoint (shift (R i) u) (shift (R j) v)) :
    ∃G,Built R (insert i (insert j s)) G ∧ G.card ≤ F.card+(R i).card+(R j).card := by
  obtain ⟨u,v,a,b,c⟩ := poss
  let A := shift (R i) u
  let B := shift (R j) v
  have left := join P (move (one R i) u) a
  have both := join left (move (one R j) v) (Finset.disjoint_union_left.mpr ⟨b,c⟩)
  refine ⟨F∪A∪B,?_,?_⟩
  · convert both using 1 <;> ext x <;> simp <;> tauto
  · have h₁:=card_union_le F A
    have h₂:=card_union_le (F∪A) B
    change (F∪A∪B).card ≤ _
    simpa only [A,B,shift,card_map] using h₂.trans (Nat.add_le_add_right h₁ _)
end ToroidalSide50MixedBuild

namespace ToroidalSide50MixedBuild
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalLinkedPairs
variable {I : Type*} [DecidableEq I]
def res (x : K) : Fin 10 := ⟨x.val%10,Nat.mod_lt _ (by decide)⟩
def long (d : K) : Prop := d.val%10≠0 ∧ d≠25
def narrow (A : Finset K) : Prop := ∃r, ∀x∈A,res x=r
private theorem res_add (x y : K) : res (x+y)=res x+res y := by
  revert x y; decide +kernel
private theorem repr (r : Fin 10) : res (Fin.ofNat 50 r.val)=r := by
  revert r; decide +kernel
private theorem nine : ∀d : K, long d → ∀k : Fin 10, k≠0 → k.val • d≠0 := by
  unfold long; decide +kernel
private theorem direction : ∀a b : K, a≠0→b≠0→a≠b→
    (res a=0 ∧ res b=0) ∨ long a ∨ long b ∨ long (b-a) := by
  unfold long; decide +kernel
theorem broad {A : Finset K} (sz : A.card=3) (no : ¬narrow A) :
    ∃a∈A,∃b∈A,a≠b ∧ long (b-a) := by
  obtain ⟨x,y,z,xy,xz,yz,shape⟩ := card_eq_three.mp sz
  have hx : x∈A := by simp [shape]
  have hy : y∈A := by simp [shape]
  have hz : z∈A := by simp [shape]
  rcases direction (y-x) (z-x) (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm)
    (fun h=> yz (sub_left_inj.mp h)) with ⟨a,b⟩|a|b|c
  · exfalso; apply no
    refine ⟨res x,?_⟩
    have eq (t : K) (h : res (t-x)=0) : res t=res x := by
      rw [←sub_add_cancel t x,res_add,h,zero_add]
    intro t ht
    simp only [shape,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rfl
    · exact eq _ a
    · exact eq _ b
  · exact ⟨x,hx,y,hy,xy,a⟩
  · exact ⟨x,hx,z,hz,xz,b⟩
  · exact ⟨y,hy,z,hz,yz,by simpa only [sub_sub_sub_cancel_right] using c⟩
theorem make_link (A B : Finset K) (szA : A.card=3) (szB : B.card=3) (d : K) (hd : long d) :
    ∃u,Disjoint A (shift B u) ∧ linked (A∪shift B u) d := by
  have size := diff_le A B
  rw [szA,szB] at size
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have pos := card_pos.mpr ⟨a-b,member.mpr ⟨a,ha,b,hb,rfl⟩⟩
  let k : Fin 10 := ⟨(diff A B).card,by omega⟩
  have nk : k≠0 := fun eq=> by
    have val := congrArg Fin.val eq
    change (diff A B).card=0 at val
    omega
  obtain ⟨w,hw,out⟩ := ToroidalSide50MixedEscape.boundary (S:=diff A B) (nine d hd k nk)
  obtain ⟨x,hx,y,hy,eq⟩ := member.mp hw
  refine ⟨w+d,avoid out,x,mem_union_left _ hx,mem_union_right _ (mem_map.mpr ⟨y,hy,?_⟩)⟩
  change y+(w+d)=x+d
  rw [←eq]; abel
theorem block (R : I→Finset K) (i j : I) (ri : (R i).card=3) (rj : (R j).card=3)
    (d : K) (hd : long d) : ∃U,Built R {i,j} U ∧ U.card=6 ∧ linked U d := by
  obtain ⟨u,dis,l⟩ := make_link (R i) (R j) ri rj d hd
  refine ⟨_,?_,?_,l⟩
  · simpa using join (one R i) (move (one R j) u) dis
  · rw [card_union_of_disjoint dis]; simp [shift,ri,rj]
theorem linked_move {U : Finset K} {d : K} (l : linked U d) (t : K) : linked (shift U t) d := by
  obtain ⟨x,h,hh⟩ := l
  exact ⟨x+t,mem_map.mpr ⟨x,h,rfl⟩, mem_map.mpr ⟨x+d,hh,by change x+d+t=x+t+d; abel⟩⟩
theorem linked_sub {U V : Finset K} {d : K} (s : U⊆V) (h : linked U d) : linked V d := by
  obtain ⟨x,h,e⟩ := h; exact ⟨x,s h,s e⟩
theorem long_seven (R : I→Finset K) (i j c d e f g : I)
    (all : ∀a∈({i,j,c,d,e,f,g} : Finset I),(R a).card=3)
    (bi : ¬narrow (R i)) (bj : ¬narrow (R j)) :
    ∃F,Built R {i,j,c,d,e,f,g} F ∧ F.card ≤ 21 := by
  obtain ⟨a,ha,b,hb,ab,h₁⟩ := broad (all i (by simp)) bi
  obtain ⟨x,hx,y,hy,xy,h₂⟩ := broad (all j (by simp)) bj
  obtain ⟨U,bu,szU,linkU⟩ := block R c d (all _ (by simp)) (all _ (by simp)) _ h₁
  obtain ⟨V,bv,szV,linkV⟩ := block R e f (all _ (by simp)) (all _ (by simp)) _ h₂
  obtain ⟨u,dis⟩ := any_shift U V ((diff_le U V).trans_lt (by simp [szU,szV]))
  let W := U∪shift V u
  have szW : W.card=12 := by dsimp [W]; rw [card_union_of_disjoint dis]; simp [shift,szU,szV]
  obtain ⟨v,vg⟩ := any_shift W (R g) ((diff_le _ _).trans_lt (by simp [szW,all g (by simp)]))
  let T := W∪shift (R g) v
  have szT : T.card=15 := by dsimp [T]; rw [card_union_of_disjoint vg]; simp [shift,szW,all g (by simp)]
  have l₁ : linked T (b-a) := linked_sub (subset_union_left.trans (show W⊆T from subset_union_left)) linkU
  have l₂ : linked T (y-x) := linked_sub (subset_union_right.trans (show W⊆T from subset_union_left)) (linked_move linkV u)
  have cost₁ := already_linked T (R i) a b _ ha hb ab rfl l₁
  have cost₂ := already_linked T (R j) x y _ hx hy xy rfl l₂
  have cost₃ := diff_le (R j) (R i)
  rw [szT,all i (by simp)] at cost₁
  rw [szT,all j (by simp)] at cost₂
  rw [all i (by simp),all j (by simp)] at cost₃
  have built := join (join bu (move bv u) dis) (move (one R g) v) vg
  obtain ⟨F,placed,cap⟩ := add_two built i j (two_moves T (R i) (R j) (Or.inl ⟨by omega,by omega,cost₃⟩))
  refine ⟨F,?_,?_⟩
  · convert placed using 1 <;> ext z <;> simp <;> tauto
  · change F.card ≤ T.card+(R i).card+(R j).card at cap
    rw [szT,all i (by simp),all j (by simp)] at cap
    exact cap
end ToroidalSide50MixedBuild

namespace ToroidalSide50MixedBuild
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalLinkedPairs
variable {I : Type*} [DecidableEq I]
private theorem residue_add (x y : K) : res (x+y)=res x+res y := by
  revert x y; decide +kernel
private theorem residue_rep (r : Fin 10) : res (Fin.ofNat 50 r.val)=r := by
  revert r; decide +kernel
theorem add_narrow (R : I→Finset K) (s : Finset I) (ns : ∀i∈s,narrow (R i))
    (sz : ∀i∈s,(R i).card=3) (t : Finset I) (F : Finset K) (old : Built R t F)
    (cap : (F.image res).card+s.card ≤ 10) :
    ∃G,Built R (s∪t) G ∧ G.card ≤ F.card+3*s.card := by
  classical
  induction s using Finset.induction_on generalizing t F with
  | empty => exact ⟨F,by simpa using old,by simp⟩
  | @insert i s fresh ih =>
    have step := card_insert_of_notMem fresh
    rw [step] at cap
    obtain ⟨r,hr⟩ := ns i (mem_insert_self ..)
    obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (F.image res).card<(univ : Finset (Fin 10)).card by simp; omega)
    let u := Fin.ofNat 50 (z-r).val
    have all (x : K) (hx:x∈shift (R i) u) : res x=z := by
      obtain ⟨a,ha,e⟩:=mem_map.mp hx
      change a+u=x at e
      rw [←e,residue_add,hr _ ha,residue_rep]
      abel
    have dis : Disjoint F (shift (R i) u) := disjoint_left.mpr (fun x hx hy=>
      out ((all x hy) ▸ mem_image_of_mem res hx))
    let V := F∪shift (R i) u
    have image_sub : V.image res⊆insert z (F.image res) := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      rcases mem_union.mp hx with a|b
      · exact mem_insert_of_mem (mem_image_of_mem res a)
      · exact mem_insert.mpr (Or.inl (all x b))
    have next := join old (move (one R i) u) dis
    have width : (V.image res).card+s.card ≤ 10 := by
      have B:=card_le_card image_sub
      rw [card_insert_of_notMem out] at B
      omega
    obtain ⟨G,place,bound⟩ := ih (fun j h=> ns j (mem_insert_of_mem h))
      (fun j h=> sz j (mem_insert_of_mem h)) (t∪{i}) V next width
    refine ⟨G,?_,?_⟩
    · convert place using 1 <;> ext j <;> simp <;> tauto
    · have vsize : V.card=F.card+3 := by
        dsimp [V];rw [card_union_of_disjoint dis];simp [shift,sz i (mem_insert_self ..)]
      rw [vsize] at bound
      rw [step];omega
private theorem five {s : Finset I} (sz : s.card=5) : ∃a b c d e:I,s={a,b,c,d,e} := by
  have h : s.toList.length=5 := by simpa
  have list (l : List I) (hl : l.length=5) : ∃a b c d e,l=[a,b,c,d,e] := by
    rcases l with _|⟨a,l⟩; · simp at hl
    rcases l with _|⟨b,l⟩; · simp at hl
    rcases l with _|⟨c,l⟩; · simp at hl
    rcases l with _|⟨d,l⟩; · simp at hl
    rcases l with _|⟨e,l⟩; · simp at hl
    have z : l=[] := by simpa using hl
    exact ⟨a,b,c,d,e,by rw [z]⟩
  obtain ⟨a,b,c,d,e,eq⟩ := list _ h
  exact ⟨a,b,c,d,e,by simpa using congrArg List.toFinset eq⟩
theorem seven (R : I→Finset K) (s : Finset I) (sz : s.card=7)
    (rows : ∀i∈s,(R i).card=3) : ∃F,Built R s F ∧ F.card ≤ 21 := by
  classical
  by_cases two : ∃i∈s,∃j∈s,i≠j ∧ ¬narrow (R i) ∧ ¬narrow (R j)
  · obtain ⟨i,hi,j,hj,ne,bi,bj⟩ := two
    have hj' : j∈s.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
    have ht : ((s.erase i).erase j).card=5 := by rw [card_erase_of_mem hj',card_erase_of_mem hi,sz]
    obtain ⟨a,b,c,d,e,eq⟩ := five ht
    have decomp : s={i,j,a,b,c,d,e} := by
      rw [←eq,insert_erase hj',insert_erase hi]
    rw [decomp] at rows ⊢
    exact long_seven R i j a b c d e rows bi bj
  · obtain ⟨i,hi,special⟩ : ∃i∈s,∀j∈s.erase i,narrow (R j) := by
      by_cases some : ∃i∈s,¬narrow (R i)
      · obtain ⟨i,hi,bi⟩ := some
        refine ⟨i,hi,fun j hj=>?_⟩
        by_contra bj
        exact two ⟨i,hi,j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm,bi,bj⟩
      · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
        exact ⟨i,hi,fun j hj=> by by_contra bj; exact some ⟨j,(mem_erase.mp hj).2,bj⟩⟩
    have si := rows i hi
    have rest : (s.erase i).card=6 := by rw [card_erase_of_mem hi,sz]
    have room : ((R i).image res).card+(s.erase i).card ≤ 10 := by
      have l := card_image_le (s:=R i) (f:=res)
      omega
    obtain ⟨G,g,cap⟩ := add_narrow R (s.erase i) special
      (fun j h=> rows j (mem_erase.mp h).2) {i} (R i) (one R i) room
    have eq : s.erase i∪{i}=s := by rw [union_comm,singleton_union,insert_erase hi]
    exact ⟨G,eq ▸ g,by omega⟩
theorem seven_three (R : I→Finset K) (t p : Finset I) (tc : t.card=7) (pc : p.card=3)
    (three : ∀i∈t,(R i).card=3) (two : ∀i∈p,(R i).card=2) : joint R (t∪p) := by
  classical
  obtain ⟨i,j,k,_,_,_,eq⟩ := card_eq_three.mp pc
  rw [eq] at two ⊢
  obtain ⟨F,placed,cap⟩ := seven R t tc three
  have ci:=two i (by simp); have cj:=two j (by simp); have ck:=two k (by simp)
  obtain ⟨u,free⟩ := any_shift F (R k) ((diff_le _ _).trans_lt (by simp only [ck,Fintype.card_fin];omega))
  let U := F∪shift (R k) u
  have sz : U.card ≤ 23 := by dsimp [U];rw [card_union_of_disjoint free];simp [shift,ck];omega
  have fa := diff_le U (R i);have fb := diff_le U (R j);have ab := diff_le (R j) (R i)
  rw [ci] at fa ab;rw [cj] at fb ab
  obtain ⟨V,out,_⟩ := add_two (join placed (move (one R k) u) free) i j
    (two_moves U _ _ (Or.inr ⟨by omega,by omega,ab⟩))
  obtain ⟨h,_,sep⟩:=out
  refine ⟨h,?_⟩
  have seteq : t∪{i,j,k}=insert i (insert j (t∪{k})) := by ext w;simp
  rwa [seteq]
end ToroidalSide50MixedBuild
theorem solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro t lower upper
  apply ToroidalSide50.fewer_pairs (t:=t) (p:=17-2*t) _ (by omega)
  interval_cases t
  · exact ToroidalSide50Parity.place3
  · exact ToroidalSide50Parity.place4
  · exact ToroidalSide50Parity.place5
  · exact ToroidalSide50Parity.place6
  · intro R P T _ pc tc two three
    change ToroidalLinkedPairs.joint R (P∪T)
    rw [Finset.union_comm P T]
    exact ToroidalSide50MixedBuild.seven_three R T P tc pc three two
end Side50NativeLeaf4
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := Side50NativeLeaf4.solution
