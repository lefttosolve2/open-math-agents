import OMAReductions.R_opg_erdos_szekeres_conjecture_R2

-- Credit: @vincentkoc
/-!
The classical nine-point convex pentagon theorem. Erdős and Szekeres credited Makai
in their 1935 paper. Their later account also credited Turán. The R2 reduction
by @Oceanswave supplies the signed four-point test and the Carathéodory argument.

Choose an extreme point by a separating linear functional. In coordinates centered
at that point, write u for the positive functional and y for the vertical displacement.
Sending each of the other eight points to (y/u, 1/u) preserves orientation signs.
In increasing slope order, the four triangle signs of each quadruple change at most
once. A quadruple with four positive signs makes a pentagon with the extreme point.
Five of the eight form a convex pentagon whenever, on those five, each triple sign
depends only on its middle index.

The finite certificate resolves 613 valid forbidden patterns to the empty clause in
3,528 steps. Each instruction stores the two parent indices in its low and next
16 bits and the pivot index above them. CaDiCaL generated the original LRAT trace.
Lean checks the binary resolutions and their geometric meaning.

For earlier Lean work connecting convex polygons and SAT, see Subercaseaux et al.,
Formal Verification of the Empty Hexagon Number, ITP 2024, particularly the
nonempty polygon framework Geo.gon_theorem. This proof uses the orientation test
and certificate below. Prepared with OpenAI Codex.
-/

namespace NinePointPentagon
namespace Audit
abbrev Triple := ℕ × ℕ × ℕ
def index (t : Triple) : ℕ := t.2.2.choose 3+t.2.1.choose 2+t.1
def flags (k : ℕ) : List Bool := (List.range 4).map (fun j => k.testBit j)
def turns (a b c d : Bool) : Bool :=
  ((a != c)||(b==a)) && ((a != d)||(b==a)) && ((a != d)||(c==a)) && ((b != d)||(c==b))

structure Event where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  code : ℕ
  pent : Bool
deriving Inhabited,DecidableEq
def triples4 (a b c d : ℕ) : List Triple :=
  [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]
def triples5 (a b c d e : ℕ) : List Triple :=
  [(a,b,c),(a,b,d),(a,b,e),(a,c,d),(a,c,e),(a,d,e),
    (b,c,d),(b,c,e),(b,d,e),(c,d,e)]
def middleBit (r : Event) (j : ℕ) := r.code.testBit (if j=r.b then 0 else if j=r.c then 1 else 2)
def Event.atoms (r : Event) : List (Triple × Bool) :=
  if r.pent then (triples5 r.a r.b r.c r.d r.e).map (fun t => (t,middleBit r t.2.1))
  else (triples4 r.a r.b r.c r.d).zip (flags r.code)

def Event.valid (r : Event) : Bool :=
  decide (r.a<r.b ∧ r.b<r.c ∧ r.c<r.d) && (if r.pent then decide (r.d<r.e ∧ r.e<8)
  else decide (r.d<8) && (!turns (r.code.testBit 0) (r.code.testBit 1)
    (r.code.testBit 2) (r.code.testBit 3) || r.code==15))
end Audit
end NinePointPentagon

namespace NinePointPentagon
abbrev Pt := EuclideanSpace ℝ (Fin 2)
noncomputable def area (a b c : Pt) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
noncomputable def sign (z : ℝ) : Bool := decide (0<z)
def middle (a b c : Bool) := (a != c) || (b == a)
def monoFour (a b c d : Bool) := middle a b c && middle a b d && middle a c d && middle b c d

lemma sign_between {x y z A B C : ℝ} (ha : 0<A) (hb : 0<B) (hc : 0<C)
    (he : A*y=B*x+C*z) : middle (sign x) (sign y) (sign z)=true := by
  by_cases hx : 0<x <;> by_cases hz : 0<z
  · have hy : 0<y := by
      have pos := add_pos (mul_pos hb hx) (mul_pos hc hz)
      rw [←he] at pos
      exact pos_of_mul_pos_right pos ha.le
    simp [middle,sign,hx,hy,hz]
  · simp [middle,sign,hx,hz]
  · simp [middle,sign,hx,hz]
  · have hy : ¬0<y := by
      have no := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hx))
        (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hz))
      rw [←he] at no
      exact fun h => (not_lt_of_ge no) (mul_pos ha h)
    simp [middle,sign,hx,hy,hz]

theorem monotone_orientations (a b c d : Pt)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) :
    monoFour (sign (area a b c)) (sign (area a b d)) (sign (area a c d))
        (sign (area b c d)) = true := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  unfold monoFour
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sign_between (sub_pos.mpr hac) (sub_pos.mpr had) (sub_pos.mpr hab)
      (by unfold area;ring),sign_between (sub_pos.mpr hbc) (sub_pos.mpr hbd) (sub_pos.mpr hab)
      (by unfold area;ring)⟩,sign_between (sub_pos.mpr hbc) (sub_pos.mpr hcd) (sub_pos.mpr hac)
      (by unfold area;ring)⟩,sign_between (sub_pos.mpr hbd) (sub_pos.mpr hcd) (sub_pos.mpr had)
      (by unfold area;ring)⟩

noncomputable def width (t : ℝ) (p q : Pt) := q 0-p 0+t*(q 1-p 1)
noncomputable def project (t : ℝ) (p q : Pt) : Pt :=
  !₂[(q 1-p 1)/width t p q,1/width t p q]

theorem project_area (t : ℝ) (p a b c : Pt)
    (ha : width t p a ≠ 0) (hb : width t p b ≠ 0) (hc : width t p c ≠ 0) :
    area (project t p a) (project t p b) (project t p c) *
        (width t p a*width t p b*width t p c) = area a b c := by
  change (((b 1-p 1)/width t p b-(a 1-p 1)/width t p a)*
        (1/width t p c-1/width t p a)-
        (1/width t p b-1/width t p a)*((c 1-p 1)/width t p c-(a 1-p 1)/width t p a))*
        (width t p a*width t p b*width t p c)=_
  field_simp [ha,hb,hc]
  unfold width area
  ring

theorem pivot_area (t : ℝ) (p a b : Pt)
    (ha : width t p a ≠ 0) (hb : width t p b ≠ 0) :
    ((project t p b) 0-(project t p a) 0)*(width t p a*width t p b)=area p a b := by
  change ((b 1-p 1)/width t p b-(a 1-p 1)/width t p a)*(width t p a*width t p b)=_
  field_simp [ha,hb]
  unfold width area
  ring
end NinePointPentagon

namespace NinePointPentagon
open OMA.S_opg_erdos_szekeres_conjecture
open OMA.R_opg_erdos_szekeres_conjecture_R2
noncomputable def linear (t : ℝ) (p : Pt) := p 0+t*p 1

theorem separating (S : Finset Pt) : ∃ t : ℝ, Set.InjOn (linear t) S := by
  classical
  let bad (z : Pt×Pt) := (z.2 0-z.1 0)/(z.1 1-z.2 1)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S×ˢS).image bad)
  refine ⟨t,?_⟩
  intro a ha b hb he
  change a 0+t*a 1=b 0+t*b 1 at he
  by_cases h : a 1=b 1
  · ext j
    fin_cases j
    · change a 0=b 0
      rw [h] at he
      linarith
    · exact h
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
    change (b 0-a 0)/(a 1-b 1)=t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith only [he]

theorem frame (S : Finset Pt) (gp : IsGeneralPosition S) (hn : 9 ≤ S.card) :
    ∃ p ∈ S, ∃ f : Fin 8 → Pt,
    (∀ i, f i ∈ S ∧ f i ≠ p) ∧ Function.Injective f ∧
    (∀ i j, i<j → 0<area p (f i) (f j)) ∧
    ∀ i j k l, i<j → j<k → k<l →
      monoFour (sign (area (f i) (f j) (f k))) (sign (area (f i) (f j) (f l)))
        (sign (area (f i) (f k) (f l))) (sign (area (f j) (f k) (f l)))=true := by
  classical
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨t,ht⟩ := separating T
  obtain ⟨p,hp,hmin⟩ := T.exists_min_image (linear t) (Finset.card_pos.mp (by omega))
  let E := T.erase p
  have rem {q : Pt} (hq : q ∈ E) := Finset.mem_erase.mp (show q ∈ T.erase p from hq)
  have pos {q : Pt} (hq : q ∈ E) : 0<width t p q := by
    have ne : linear t p ≠ linear t q := fun h => (rem hq).1 (ht hp (rem hq).2 h).symm
    have lt := lt_of_le_of_ne (hmin q (rem hq).2) ne
    unfold linear at lt
    unfold width
    linarith
  let slope := fun q => (project t p q) 0
  have inj : Set.InjOn slope E := by
    intro a ha b hb he
    by_contra ne
    have h₀ := pivot_area t p a b (pos ha).ne' (pos hb).ne'
    change (project t p a) 0=(project t p b) 0 at he
    rw [he,sub_self,zero_mul] at h₀
    exact (orient_ne (orient:=area) (fun _ _ _ => rfl) (rem ha).1.symm
      (gp p (hTS hp) a (hTS (rem ha).2) b (hTS (rem hb).2) (rem ha).1.symm ne (rem hb).1.symm)) h₀.symm
  let K := E.image slope
  have hK : K.card=8 := by
    rw [show K=E.image slope from rfl,Finset.card_image_of_injOn inj]
    simp [E,Finset.card_erase_of_mem hp,hT]
  choose f hf hs using fun i : Fin 8 => Finset.mem_image.mp (K.orderEmbOfFin_mem hK i)
  have sm : StrictMono (fun i => slope (f i)) := by
    intro i j hij; change slope (f i) < slope (f j); rw [hs i,hs j];exact (K.orderEmbOfFin hK).strictMono hij
  have ident (i j k : Fin 8) : sign (area (project t p (f i)) (project t p (f j)) (project t p (f k)))=
      sign (area (f i) (f j) (f k)) := by
    rw [←project_area t p (f i) (f j) (f k) (pos (hf i)).ne' (pos (hf j)).ne' (pos (hf k)).ne']
    simp only [sign,mul_pos_iff_of_pos_right (mul_pos (mul_pos (pos (hf i)) (pos (hf j))) (pos (hf k)))]
  refine ⟨p,hTS hp,f,fun i => ⟨hTS (rem (hf i)).2,(rem (hf i)).1⟩,
    fun i j hij => sm.injective (congrArg slope hij),?_,?_⟩
  · intro i j hij
    rw [←pivot_area t p (f i) (f j) (pos (hf i)).ne' (pos (hf j)).ne']
    exact mul_pos (sub_pos.mpr (sm hij)) (mul_pos (pos (hf i)) (pos (hf j)))
  · intro i j k l hij hjk hkl
    simpa only [ident] using monotone_orientations (project t p (f i)) (project t p (f j))
      (project t p (f k)) (project t p (f l)) (sm hij) (sm hjk) (sm hkl)
end NinePointPentagon

namespace NinePointPentagon
open OMA.S_opg_erdos_szekeres_conjecture
open OMA.R_opg_erdos_szekeres_conjecture_R2
noncomputable def quadProd (p q r s : Pt) :=
  area p q r*area p q s*area p r s*area q r s

lemma five_of_quads (S : Finset Pt) (v : Fin 5 → Pt) (hv : Function.Injective v)
    (hS : ∀ i, v i ∈ S) (hq : ∀ i j k l, i<j → j<k → k<l → 0<quadProd (v i) (v j) (v k) (v l)) :
    ∃ T ⊆ S, T.card=5 ∧ InConvexPosition T := by
  classical
  let T := Finset.univ.image v
  have hn : T.card=5 := by simp [T,Finset.card_image_of_injective _ hv]
  refine ⟨T,fun x hx => ?_,hn,convex_of_four T (by omega) ?_⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx;exact hS i
  intro U hU h4
  let C := Finset.univ.filter (fun i => v i ∈ U)
  have im : C.image v=U := by
    ext x
    constructor
    · intro hx;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hi).2
    · intro hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hU hx)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have hC : C.card=4 := by rw [←im,Finset.card_image_of_injective _ hv] at h4;exact h4
  let e := C.orderEmbOfFin hC
  have eu : Finset.univ.image (fun i : Fin 4 => v (e i))=U := by
    change Finset.univ.image (v ∘ (C.orderEmbOfFin hC))=U
    rw [←Finset.image_image,Finset.image_orderEmbOfFin_univ,im]
  have four : (Finset.univ:Finset (Fin 4))={0,1,2,3} := by decide
  rw [four] at eu
  simp only [Finset.image_insert,Finset.image_singleton] at eu
  rw [←eu]
  exact convex_four (orient:=area) (quad:=quadProd) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (hq (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide)) (e.strictMono (by decide))
      (e.strictMono (by decide)))

lemma couple {x y : ℝ} (hx : x≠0) (hy : y≠0) (he : sign x=sign y) : 0<x*y := by
  have he' : 0<x ↔ 0<y := by simpa [sign] using he
  rcases lt_or_gt_of_ne hx with hn|hp
  · exact mul_pos_of_neg_of_neg hn (lt_of_le_of_ne (le_of_not_gt (fun h => (not_lt_of_gt hn) (he'.mpr h))) hy)
  · exact mul_pos hp (he'.mp hp)

theorem five_of_middle (S : Finset Pt) (gp : IsGeneralPosition S) (v : Fin 5 → Pt)
    (hv : Function.Injective v) (hS : ∀ i, v i ∈ S) (s : Fin 5 → Bool)
    (hs : ∀ i j k, i<j → j<k → sign (area (v i) (v j) (v k))=s j) :
    ∃ T ⊆ S,T.card=5 ∧ InConvexPosition T := by
  apply five_of_quads S v hv hS
  intro i j k l ij jk kl
  have nz (a b c : Fin 5) (ab : a<b) (bc : b<c) : area (v a) (v b) (v c) ≠ 0 :=
    orient_ne (orient:=area) (fun _ _ _ => rfl) (hv.ne ab.ne)
      (gp _ (hS a) _ (hS b) _ (hS c) (hv.ne ab.ne) (hv.ne bc.ne) (hv.ne (ab.trans bc).ne))
  unfold quadProd
  rw [mul_assoc (area (v i) (v j) (v k)*area (v i) (v j) (v l))]
  exact mul_pos (couple (nz i j k ij jk) (nz i j l ij (jk.trans kl))
        ((hs i j k ij jk).trans (hs i j l ij (jk.trans kl)).symm))
    (couple (nz i k l (ij.trans jk) kl) (nz j k l jk kl)
        ((hs i k l (ij.trans jk) kl).trans (hs j k l jk kl).symm))
end NinePointPentagon

namespace NinePointPentagon
open OMA.S_opg_erdos_szekeres_conjecture Audit
theorem enumThree : ∀ i j k : Fin 5, i<j → j<k →
      (i,j,k)=(0,1,2) ∨
      (i,j,k)=(0,1,3) ∨
      (i,j,k)=(0,1,4) ∨
      (i,j,k)=(0,2,3) ∨
      (i,j,k)=(0,2,4) ∨
      (i,j,k)=(0,3,4) ∨
      (i,j,k)=(1,2,3) ∨
      (i,j,k)=(1,2,4) ∨
      (i,j,k)=(1,3,4) ∨
      (i,j,k)=(2,3,4) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

noncomputable def indexedSign (g : ℕ → Pt) (t : Triple) : Bool := sign (area (g t.1) (g t.2.1) (g t.2.2))

theorem selected (S : Finset Pt) (gp : IsGeneralPosition S) (g : ℕ → Pt)
    (mem : ∀ i, i<9 → g i ∈ S) (inj : ∀ i j, i<9 → j<9 → g i=g j → i=j)
    (a b c d e : ℕ) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ee : e<9)
    (s : ℕ → Bool) (hs : ∀ t ∈ triples5 a b c d e, indexedSign g t=s t.2.1) :
    ∃ T ⊆ S,T.card=5 ∧ InConvexPosition T := by
  let I : Fin 5 → ℕ := ![a,b,c,d,e]
  have lt (i : Fin 5) : I i<9 := by fin_cases i <;> dsimp [I] <;> omega
  have inc : Function.Injective I := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (change _=_ at h; dsimp [I] at h; omega)
  apply five_of_middle S gp (fun i => g (I i))
    (fun i j h => inc (inj (I i) (I j) (lt i) (lt j) h)) (fun i => mem _ (lt i)) (fun j => s (I j))
  intro i j k ij jk
  apply hs (I i,I j,I k)
  have cases' := enumThree i j k ij jk
  simp only [Prod.mk.injEq] at cases'
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals simp [I,triples5]

noncomputable def shifted (g : ℕ → Pt) (t : Triple) := indexedSign g (t.1+1,t.2.1+1,t.2.2+1)

theorem event_select (S : Finset Pt) (gp : IsGeneralPosition S) (g : ℕ → Pt)
    (mem : ∀ i, i<9 → g i ∈ S) (inj : ∀ i j, i<9 → j<9 → g i=g j → i=j)
    (pivot : ∀ a b, a<b → b<8 → indexedSign g (0,a+1,b+1)=true)
    (ordered : ∀ a b c d, a<b → b<c → c<d → d<8 →
      turns (shifted g (a,b,c)) (shifted g (a,b,d)) (shifted g (a,c,d)) (shifted g (b,c,d))=true)
    (r : Event) (valid : r.valid=true) (hit : ∀ z ∈ r.atoms, shifted g z.1=z.2) :
    ∃ T ⊆ S,T.card=5 ∧ InConvexPosition T := by
  obtain ⟨a,b,c,d,e,code,ph⟩ := r
  cases ph with
  | false =>
    let r : Event := ⟨a,b,c,d,e,code,false⟩
    change r.valid=true at valid
    simp only [r,Event.valid, Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨ab,bc,cd⟩,hd,rest⟩ := valid
    have h0 : shifted g (a,b,c)=code.testBit 0 := hit ((a,b,c),code.testBit 0) (by
      change ((a,b,c),code.testBit 0) ∈ [((a,b,c),code.testBit 0),((a,b,d),code.testBit 1),((a,c,d),code.testBit 2),((b,c,d),code.testBit 3)]
      simp)
    have h1 : shifted g (a,b,d)=code.testBit 1 := hit ((a,b,d),code.testBit 1) (by
      change ((a,b,d),code.testBit 1) ∈ [((a,b,c),code.testBit 0),((a,b,d),code.testBit 1),((a,c,d),code.testBit 2),((b,c,d),code.testBit 3)]
      simp)
    have h2 : shifted g (a,c,d)=code.testBit 2 := hit ((a,c,d),code.testBit 2) (by
      change ((a,c,d),code.testBit 2) ∈ [((a,b,c),code.testBit 0),((a,b,d),code.testBit 1),((a,c,d),code.testBit 2),((b,c,d),code.testBit 3)]
      simp)
    have h3 : shifted g (b,c,d)=code.testBit 3 := hit ((b,c,d),code.testBit 3) (by
      change ((b,c,d),code.testBit 3) ∈ [((a,b,c),code.testBit 0),((a,b,d),code.testBit 1),((a,c,d),code.testBit 2),((b,c,d),code.testBit 3)]
      simp)
    have good := ordered a b c d ab bc cd hd
    rw [h0,h1,h2,h3] at good
    have hcode : code=15 := by
      rw [good] at rest
      simpa only [Bool.not_true,Bool.false_or,beq_iff_eq] using rest
    subst code
    apply selected S gp g mem inj 0 (a+1) (b+1) (c+1) (d+1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => true)
    intro t ht
    simp only [triples5,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pivot a b (by omega) (by omega)
    · exact pivot a c (by omega) (by omega)
    · exact pivot a d (by omega) (by omega)
    · exact pivot b c (by omega) (by omega)
    · exact pivot b d (by omega) (by omega)
    · exact pivot c d (by omega) (by omega)
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  | true =>
    let r : Event := ⟨a,b,c,d,e,code,true⟩
    change r.valid=true at valid
    simp only [r,Event.valid,if_true,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨ab,bc,cd⟩,de,he⟩ := valid
    have phase (i j k : ℕ) (h : (i,j,k) ∈ triples5 a b c d e) :
        shifted g (i,j,k)=middleBit r j := by
      apply hit ((i,j,k),middleBit r j)
      exact List.mem_map.mpr ⟨(i,j,k),h,rfl⟩
    apply selected S gp g mem inj (a+1) (b+1) (c+1) (d+1) (e+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun j => middleBit r (j-1))
    intro t ht
    simp only [triples5,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact phase a b c (by simp [triples5])
    · exact phase a b d (by simp [triples5])
    · exact phase a b e (by simp [triples5])
    · exact phase a c d (by simp [triples5])
    · exact phase a c e (by simp [triples5])
    · exact phase a d e (by simp [triples5])
    · exact phase b c d (by simp [triples5])
    · exact phase b c e (by simp [triples5])
    · exact phase b d e (by simp [triples5])
    · exact phase c d e (by simp [triples5])
end NinePointPentagon

namespace NinePointPentagon.Audit
def decode (k : ℕ) : Triple :=
  let ts := ((List.range 8).sublistsLen 3).map (fun l => ((l[0]!,l[1]!,l[2]!) : Triple))
  (ts.find? (fun t => index t==k)).getD (0,0,0)

theorem decoder_table : ∀ a b c : Fin 8, a<b → b<c →
    index (a.val,b.val,c.val)<56 ∧ decode (index (a.val,b.val,c.val))=(a.val,b.val,c.val) := by
  decide +kernel

end NinePointPentagon.Audit

namespace NinePointPentagon.Audit
abbrev Clause := ℕ × ℕ
def Sat (σ : ℕ → Bool) (c : Clause) : Prop :=
  (∃ j, c.1.testBit j=true ∧ σ j=true) ∨ (∃ j, c.2.testBit j=true ∧ σ j=false)

def withoutBit (x k : ℕ) := x ^^^ (x &&& 2^k)
lemma bit_omit (x k j : ℕ) (hne : k≠j) : (withoutBit x k).testBit j=x.testBit j := by
  simp [withoutBit,hne]
def resolve (a b : Clause) (k : ℕ) : Clause :=
  (withoutBit a.1 k ||| b.1, a.2 ||| withoutBit b.2 k)

theorem resolve_sound (σ : ℕ → Bool) (a b : Clause) (k : ℕ) (ha : Sat σ a) (hb : Sat σ b) :
    Sat σ (resolve a b k) := by
  cases hv : σ k with
  | false =>
    rcases ha with ⟨j,hj,hs⟩|⟨j,hj,hs⟩
    · have ne : k≠j := by intro eq;subst j;simp [hv] at hs
      exact Or.inl ⟨j,by simp [resolve,bit_omit _ _ _ ne,hj],hs⟩
    · exact Or.inr ⟨j,by simp [resolve,hj],hs⟩
  | true =>
    rcases hb with ⟨j,hj,hs⟩|⟨j,hj,hs⟩
    · exact Or.inl ⟨j,by simp [resolve,hj],hs⟩
    · have ne : k≠j := by intro eq;subst j;simp [hv] at hs
      exact Or.inr ⟨j,by simp [resolve,bit_omit _ _ _ ne,hj],hs⟩

def clause : List (Triple × Bool) → Clause
  | [] => (0,0)
  | (t,b)::rs =>
    let c := clause rs
    if b then (c.1,c.2 ||| 2^(index t)) else (c.1 ||| 2^(index t),c.2)

lemma clause_bad (σ : ℕ → Bool) (rs : List (Triple×Bool)) :
    ¬Sat σ (clause rs) → ∀ a ∈ rs, σ (index a.1)=a.2 := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    intro hn q hq
    rcases a with ⟨t,b⟩
    rcases List.mem_cons.mp hq with h|h
    · subst q
      cases hb : σ (index t) <;> cases b <;> first | rfl | exfalso
      · apply hn;right;exact ⟨index t,by simp [clause],hb⟩
      · apply hn;left;exact ⟨index t,by simp [clause],hb⟩
    · apply ih _ q h
      intro hs;apply hn
      rcases hs with ⟨j,hj,v⟩|⟨j,hj,v⟩
      · left;refine ⟨j,?_,v⟩;cases b <;> simp [clause,hj]
      · right;refine ⟨j,?_,v⟩;cases b <;> simp [clause,hj]

end NinePointPentagon.Audit

namespace NinePointPentagon.Audit

structure ResTable where
  sources : ℕ → ℕ
  rows : ℕ → ℕ
  steps : ℕ → ℕ

def field (f : ℕ → ℕ) (w i : ℕ) := (f (i/32) >>> (w*(i%32))) % 2^w
def sourceAt (T : ResTable) (i : ℕ) : Event :=
  let w := field T.sources 20 i
  ⟨w%8,(w>>>3)%8,(w>>>6)%8,(w>>>9)%8,(w>>>12)%8,(w>>>15)%16,w.testBit 19⟩
def rowAt (T : ResTable) (i : ℕ) : Clause :=
  let w := field T.rows 112 i
  (w%2^56,w>>>56)
def checkRow (T : ResTable) (i : ℕ) : Bool :=
  if i<613 then
    let e := sourceAt T i
    e.valid && (rowAt T i == clause e.atoms)
  else
    let w := field T.steps 40 (i-613)
    let a := w%65536
    let b := (w>>>16)%65536
    decide (a < i ∧ b < i) && (rowAt T i == resolve (rowAt T a) (rowAt T b) (w>>>32))

theorem table_implication (T : ResTable) (h : ∀ i, i<4141 → checkRow T i=true)
    (finalRow : rowAt T 4140=(0,0)) (σ : ℕ → Bool) :
    ∃ e : Event, e.valid=true ∧ ∀ l ∈ e.atoms, σ (index l.1)=l.2 := by
  classical
  by_contra no
  have allSat (i : ℕ) (hi : i<4141) : Sat σ (rowAt T i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have ok := h i hi
      by_cases small : i<613
      · simp only [checkRow,if_pos small,Bool.and_eq_true,beq_iff_eq] at ok
        rw [ok.2]
        by_contra bad
        exact no ⟨sourceAt T i,ok.1,clause_bad σ _ bad⟩
      · simp only [checkRow,if_neg small,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        obtain ⟨⟨ha,hb⟩,eq⟩ := ok
        rw [eq]
        exact resolve_sound σ _ _ _ (ih _ ha (ha.trans hi)) (ih _ hb (hb.trans hi))
  have bad := allSat 4140 (by decide)
  rw [finalRow] at bad
  simp [Sat] at bad

def checkPart (T : ResTable) (b : ℕ) : Bool :=
  (List.range (min 64 (4141-64*b))).all (fun j => checkRow T (64*b+j))

theorem rows_of_parts (T : ResTable) (h : ∀ b : Fin 65, checkPart T b=true) (i : ℕ) (hi : i<4141) :
    checkRow T i=true := by
  have b : i/64 < 65 := by omega
  have ok := List.all_eq_true.mp (h ⟨i/64,b⟩) (i%64)
  have mem : i%64 ∈ List.range (min 64 (4141-64*(i/64))) := by simp only [List.mem_range,lt_min_iff];omega
  have yes := ok mem
  change checkRow T (64*(i/64)+i%64)=true at yes
  simpa only [Nat.div_add_mod] using yes

end NinePointPentagon.Audit

namespace NinePointPentagon
open Audit OMA.S_opg_erdos_szekeres_conjecture

lemma sorted_atoms (r : Event) (v : r.valid=true) {i j k : ℕ} {b : Bool}
    (mem : ((i,j,k),b)∈r.atoms) : i<j ∧ j<k ∧ k<8 := by
  cases ph : r.pent with
  | false =>
    simp only [Event.valid,ph,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at v
    simp only [Event.atoms,ph,Bool.false_eq_true,if_false] at mem
    have h := (List.of_mem_zip mem).1
    simp only [triples4,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  | true =>
    simp only [Event.valid,ph,if_true,Bool.and_eq_true,decide_eq_true_eq] at v
    simp only [Event.atoms,ph,if_true,List.mem_map] at mem
    obtain ⟨t,ht,he⟩ := mem
    have te : t=(i,j,k) := congrArg Prod.fst he
    rw [te] at ht
    simp only [triples5,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

noncomputable def label (p : Pt) (f : Fin 8 → Pt) : ℕ → Pt
  | 0 => p
  | k+1 => if hk : k<8 then f ⟨k,hk⟩ else p

theorem geometry_of_pattern (matchAll : ∀ σ : ℕ → Bool, ∃ r : Event, r.valid=true ∧
    ∀ z ∈ r.atoms, σ (index z.1)=z.2) : OMA.R_opg_erdos_szekeres_conjecture_R2.H3 := by
  intro S gp hn
  obtain ⟨p,hp,f,hf,fi,pos,mono⟩ := frame S gp hn
  let g := label p f
  obtain ⟨r,valid,hit⟩ := matchAll (fun n => shifted g (decode n))
  refine event_select S gp g ?hmem ?hinj ?hpivot ?hordered r valid ?hmatch
  case hmatch =>
    intro z hz
    obtain ⟨⟨i,j,k⟩,b⟩ := z
    obtain ⟨ij,jk,hk⟩ := sorted_atoms r valid hz
    have tab := (decoder_table ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,hk⟩ ij jk).2
    simpa only [tab] using hit ((i,j,k),b) hz
  case hmem =>
    intro i hi
    cases i with
    | zero => exact hp
    | succ i => simpa only [g,label,dif_pos (by omega : i<8)] using (hf ⟨i,by omega⟩).1
  case hinj =>
    intro i j hi hj eq
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · have bad : p=f ⟨j,by omega⟩ := by simpa only [g,label,dif_pos (by omega : j<8)] using eq
      exact False.elim ((hf _).2 bad.symm)
    · have bad : f ⟨i,by omega⟩=p := by simpa only [g,label,dif_pos (by omega : i<8)] using eq
      exact False.elim ((hf _).2 bad)
    · have same : f ⟨i,by omega⟩=f ⟨j,by omega⟩ := by
        simpa only [g,label,dif_pos (by omega : i<8),dif_pos (by omega : j<8)] using eq
      exact congrArg Nat.succ (congrArg Fin.val (fi same))
  case hpivot =>
    intro a b ab hb
    have pp := pos ⟨a,by omega⟩ ⟨b,hb⟩ ab
    simpa only [indexedSign,g,label,dif_pos (by omega : a<8),dif_pos hb,sign,decide_eq_true_eq] using pp
  case hordered =>
    intro a b c d ab bc cd hd
    have mm := mono ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,hd⟩ ab bc cd
    simpa only [shifted,indexedSign,g,label,dif_pos (by omega : a<8),dif_pos (by omega : b<8),
      dif_pos (by omega : c<8),dif_pos hd,monoFour,turns,middle] using mm
end NinePointPentagon

namespace NinePointPentagon.Audit

def sourceWords : ℕ → ℕ
  | 0 => 0x788d0588d0688d0488d0308d0108d0208d0788c8588c8688c8488c8308c8508c8108c8208c87888858888688882888848888308885088810888208887868858688686882868848688306881068820688
  | 1 => 0x68ad048ad030ad050ad010ad020ad078ac858ac868ac848ac830ac850ac810ac820ac878a8858a8868a8848a8830a8850a8810a8820a888c68894688a468884688788d1588d1688d1308d1108d1208d1
  | 2 => 0xa58888588878b1158b1168b1128b1148b1130b1110b1120b1178b1030b1010b1020b1078b0868b0828b0850b0810b0820b088d68895688a56888568878ad158ad168ad128ad148ad120ad178ad058ad0
  | 3 => 0x10cc820cc878c8868c8848c8830c8850c8810c8820c888d8d1958d1a58d1858d1a58d0a58c878b1a58b1a68b1a28b1a48b1a50b1a10b1a20b1a78b1958b1968b1930b1910b1920b1978b1868b188d888
  | 4 => 0x10d1020d1068d0848d0830d0850d0810d0820d088e688966888668878cd158cd168cd128cd148cd130cd110cd120cd178cd058cd068cd028cd048cd030cd010cd020cd078cc858cc868cc848cc830cc8
  | 5 => 0x58d1968d1928d1948d1930d1950d1910d1920d1958d1848d1830d1850d1810d1820d188e888a68888688878d1158d1168d1128d1130d1150d1110d1120d1178d1058d1068d1028d1048d1030d1050d10
  | 6 => 0x78d5158d5168d5128d5130d5150d5110d5120d5148d5030d5010d5020d5028d4830d4810d4820d488e8d1968d1a68d1868d1868d08e8c8a68c878d1a58d1a68d1a28d1a48d1a30d1a50d1a10d1a20d1a
  | 7 => 0x20d6148d6030d6010d6020d60aead18ead196ad1a6ad186ad1a6ac878d5a58d5a68d5a48d5a30d5a10d5a20d5a78d5958d5968d5928d5948d5930d5950d5910d5920d5948d5830d5810d5820d58a6a88
  | 8 => 0x86b1a96b19a6b1986b198eb1196b11a6b1186b11a6b1886b1078d6358d6368d6328d6330d6350d6310d6320d6378d6258d6268d6248d6230d6250d6210d6220d6278d6158d6168d6130d6150d6110d61
  | 9 => 0x30ed150ed110ed120ed178ed058ed068ed028ed048ed030ed050ed010ed020ed078ec868ec828ec848ec830ec810ec820ec878e8858e8868e8828e8848e8830e8850e8810e8820e888eb1a96b1aa6b1a
  | 10 => 0x68f1128f1148f1130f1150f1110f1120f1178f1058f1068f1028f1048f1030f1050f1010f1020f1078f0858f0868f0828f0848f0830f0850f0810f0820f08976888768878ed158ed168ed128ed148ed1
  | 11 => 0x48f5030f5010f5020f5058f4828f4848f4850f4820f488f8d1978d1878d1878d078f1a58f1a68f1a28f1a48f1a30f1a50f1a10f1a20f1a68f1928f1948f1930f1910f1920f1948f188788878f1158f11
  | 12 => 0x78f5a58f5a68f5a28f5a48f5a30f5a50f5a10f5a20f5a78f5958f5968f5928f5948f5930f5950f5910f5920f5928f5848f5810f5820f5887a8878f5158f5168f5128f5148f5130f5110f5120f5128f50
  | 13 => 0x58f6368f6328f6348f6330f6350f6310f6320f6378f6258f6268f6228f6248f6230f6250f6210f6220f6278f6158f6168f6148f6130f6128f6048f6030f6010f6020f608fad197ad1a7ad187ad187ad0
  | 14 => 0x20f98a7c8887c8878f9158f9168f9128f9148f9130f9150f9110f9120f9178f9058f9068f9048f9030f9050f9010f9020f9078f8868f8830f8850f8810f8820f88a7b1a87b1a87b198fb11a7b1178f63
  | 15 => 0x30fa050fa010fa020fa08fcd1a7cd187cd1a7cd0a7cc887cc878f9a58f9a68f9a48f9a30f9a50f9a10f9a20f9a78f9958f9968f9948f9930f9950f9910f9920f9978f9868f9848f9830f9850f9810f98
  | 16 => 0x87d0878fa358fa368fa328fa348fa330fa350fa310fa320fa378fa258fa268fa228fa248fa230fa250fa210fa220fa278fa158fa168fa128fa148fa130fa150fa110fa120fa178fa058fa068fa048fa0
  | 17 => 0x48fab30fab10fab20fab78faa58faa68faa28faa48faa30faa10faa20faa78fa958fa968fa928fa948fa930fa950fa910fa920fa968fa810fa8a7d1a87d1a87d19a7d1187d1187d18a7d1087d10a7d08
  | 18 => 0x97d62a7d6287d628fd5a97d5aa7d5a87d5a87d618fd59a7d5987d598fd51a7d5187d51a7d6087d6087d58a7d5087d5087d4878fac58fac68fac28fac48fac30fac10fac20fac78fab58fab68fab28fab
  | 19 => 0x8fd6397d63a7d6387d638fd62
  | _ => 0

def rowWords : ℕ → ℕ
  | 0 => 0x2a4000000000000000000000000022400000000000080000000000002840000000000002000000000000204000000000000a0000000000000a00000000000020400000000000020000000000002840000000000008000000000000224000000000001920000000000000000000000000112000000000000800000000000018200000000000010000000000001020000000000009000000000000090000000000001020000000000011000000000000082000000000000100000000000018200000000000080000000000001120000000000007100000000000000000000000000510000000000002000000000000061000000000000100000000000002100000000000050000000000000410000000000003000000000000030000000000000410000000000005000000000000021000000000000100000000000006100000000000020000000000000510000000000000f000000000000000000000000000b000000000000040000000000000d00000000000002000000000000050000000000000a00000000000009000000000000060000000000000600000000000009000000000000020000000000000d000000000000040000000000000b
  | 1 => 0xa00400000000000800000000000080040000000000280000000000002800000000000080040000000000880000000000002004000000000008000000000000a00400000000002000000000000088040000000000640200000000000000000000000044020000000000200000000000006002000000000004000000000000400200000000002400000000000024000000000000400200000000004400000000000020020000000000040000000000006002000000000020000000000000440200000000001c0100000000000000000000000014010000000000080000000000001801000000000004000000000000100100000000000c0000000000000c000000000000100100000000001400000000000008010000000000040000000000001801000000000008000000000000140100000000000013000000000003ec0000000000006c00000000000393000000000003800000000000007f00000000000000000000000003ff000000000003480000000000000000000000000248000000000001000000000000030800000000000040000000000001400000000000020800000000000040000000000003080000000000010000000000000248
  | 2 => 0x7000000000000001c710000000000000000000000071c71000000000610400000000000000000000000041040000000000200000000000006004000000000001000000000000200400000000004100000000000040040000000000210000000000002100000000000040040000000000010000000000006004000000000020000000000000410400000000005082000000000000000000000000108000000000004002000000000000800000000000500200000000001000000000000040820000000000304100000000000000000000000030010000000000004000000000001001000000000020400000000000204000000000001001000000000000400000000000300100000000001000000000000020410000000000004030000000000f80c0000000000180c0000000000e4030000000000e00000000000001c0f000000000000000000000000fc0f0000000000d0080000000000000000000000009008000000000040000000000000c008000000000010000000000000400800000000009000000000000080080000000000500000000000004000000000000090080000000000a804000000000000000000000000880400000000002000
  | 3 => 0x100000000000018000020000000080000000000001100002000000007000010000000000000000000000600001000000001000000000000040000100000000300000000000003000000000000040000100000000500000000000002000010000000010000000000000600001000000002000000000000050000100000000001048000000000ec3000000000000c300000000000e1048000000000e00000000000000d34800000000000000000000000ed348000000000d00000000000000aaa4000000000b000000000000006592000000000c8200000000000000000000000008820000000000040000000000000c02000000000000800000000000040200000000000880000000000008020000000000048000000000000880000000000004020000000000008000000000000c02000000000004000000000000088200000000000a4100000000000000000000000008410000000000020000000000000a010000000000004000000000000240000000000008010000000000004000000000000a01000000000002000000000000084100000000000920800000000000000000000000090080000000000020000000000000041100000000071860
  | 4 => 0x2000000000001400002000000004000000000000102000200000000c00001000000000100000000000080000100000000410000000000004100000000000080000100000000810000000000004000010000000001000000000000c00001000000004000000000000081000100000000010000300000003e0000c0000000060000c000000039000030000000000000000000003f0000f0000000340000800000000000000000000024000080000000100000000000003000008000000004000000000000100000800000002400000000000020000080000000140000000000001400000000000020000080000000040000000000003000008000000010000000000000240000800000002a00004000000000000000000000220000400000000800000000000028000040000000020000000000000800004000000022000000000000200000400000000a0000000000000a00000000000020000040000000020000000000002800004000000008000000000000220000400000001900002000000000000000000000110000200000000800000000000018000020000000010000000000001000002000000009000000000000090000000000001000002
  | 5 => 0x21000100000000080000000000002800010000000001000000000000080001000000002100000000000020000100000000090000000000000900000000000020000100000000210000000000000800010000000001000000000000280001000000000800000000000021000100000000208000800000000400000000000020000080000000048000000000000480000000000020000080000000208000000000000400008000000000800000000000240000800000000400000000000020800080000000001000110000001c6000600000001c00000000000000700071000000000000000000001c700071000000184000400000000000000000000010400040000000080000000000001800004000000000400000000000080000400000001040000000000008400000000000100000400000001040000000000008000040000000004000000000001800004000000008000000000000104000400000001420002000000000000000000000102000200000000400000000000014000020000000002000000000000400002000000010200000000000100000200000000420000000000004200000000000100000200000001020000000000004000020
  | 6 => 0x18040100000000000000000000001004010000000008000000000000180001000000000004000000000008000100000000100400000000000804000000000010000100000000100400000000000800010000000000040000000000180001000000000800000000000010040100000000100000800000000402000000000004020000000000100000800000000002000000000014000080000000040000000000001002008000000004000040000000080100000000000401000000000008000040000000000100000000000c00004000000004000000000000080100400000000004000480000003b00030000000003000300000000384000480000003800000000000003400348000000000000000000003b4003480000000000000000000036a002a4000000001000120000002d8001800000002c00000000000001900192000000320002000000000000000000000022000200000000100000000000003000020000000002000000000000100002000000002200000000000020000200000000120000000000001200000000000020000200000000220000000000001000020000000002000000000000300002000000001000000000000022000200
  | 7 => 0x80000000000004080200000000040001000000000044000000000000440000000000040001000000000004000000000004400100000000004000000000000404010000000003804010080000000300c000000000004010080000038300c0000000000300c00000000380401008000003800000000000000340d008000000000000000000038340d008000002c00000000000000190640200000302008000000000000000000000020200800000000100000000000003000080000000000200000000000200008000000001020000000000010200000000000200008000000000020000000000030000800000000100000000000002020080000000028100400000000000000000000002010040000000008000000000000280004000000000010000000000008000400000000201000000000002000040000000008100000000000081000000000002000040000000020100000000000080004000000000010000000000028000400000000080000000000002010040000000020000200000000040800000000000408000000000020000200000000000800000000002400020000000004000000000000200802000000001c000000000000000701c01
  | 8 => 0x7320c8200000000280a00000000068100410000000680000000000000290a410000000000000000000006a90a41000000000040104000000598060000000000180600000000058040104000000580000000000000184610400000000000000000000598461040000006400000000000002489208000000000000000000005542508200000062008000000000000000000000004200800000000020000000000000600080000000000200000000000020008000000000420000000000002200000000000040008000000000420000000000002000800000000002000000000000600080000000002000000000000042008000000000510040000000000000000000000041004000000000100000000000005000400000000001000000000000400040000000001100000000000011000000000000400040000000004100000000000010004000000000010000000000005000400000000010000000000000410040000000004880200000000000000000000000408020000000000800000000000048002000000000008000000000000880000000000040002000000000408000000000000800200000000000800000000000480020000
  | 9 => 0xa000000000000100000000080001200000000000008000000008000020000000000001800000000800008000000000000120000000080001500000000400000000000000000110000000040000400000000000014000000004000010000000000000400000000400011000000000000100000000040000500000000000005000000000000100000000040001100000000000004000000004000010000000000001400000000400004000000000000110000000040000c800000002000000000000000000c00000000200000800000000000040000000020000880000000000008000000002000048000000000000480000000000008000000002000008000000000000c000000002000040000000000000880000000200003800000001000000000000000000280000000100001000000000000030000000010000080000000000001000000001000028000000000000200000000100001800000000000018000000000000200000000100002800000000000010000000010000080000000000003000000001000010000000000000280000000100000002008200000007300c0000000000300c00000000070200820000000700000000000000320c8200
  | 10 => 0xc000000004000002000000000000400000000400008200000000000080000000040000420000000000004200000000000080000000040000820000000000004000000004000002000000000000c00000000400004000000000000082000000040000a1000000020000000000000000008100000002000020000000000000a000000002000001000000000000200000000200008100000000000080000000020000210000000000002100000000000080000000020000810000000000002000000002000001000000000000a000000002000020000000000000810000000200006080000001000000000000000000408000000100002000000000000060000000010000008000000000002000000001000040800000000000400000000100002080000000000020800000000000400000000100004080000000000020000000010000008000000000006000000001000020000000000000408000000100000300000000c0001c800000003000000000000000001f80000000f0001a00000000800000000000000000120000000080000800000000000018000000008000020000000000000800000000800012000000000000100000000080000a000000000
  | 11 => 0x8000000008000020100000000000201000000000008000000008000000100000000000a0000000080000200000000000008010000008000040080000040000200000000000002000000004000040080000000000400000000400002008000000000040080000000000200000000400002000000000000040080000040000002000000048001d800000030000018000000300001c200000004800000000000000001da00000034800000000000000001b50000002a4001900000002000000000000000000110000000200000800000000000018000000020000010000000000000800000002000011000000000000100000000200000900000000000009000000000000100000000200001100000000000008000000020000010000000000001800000002000008000000000000110000000200001400000001000000800000000000040000000100001080000000000010000000010000048000000000000480000000000010000000010000008000000000001400000001000004000000000000108000000100001000000000800002400000000000000000000000000e3800000071000c2000000040000000000000000008200000004000040000000000
  | 12 => 0x1810000008000000000000000000101000000800000800000000000018000000080000001000000000000800000008000010100000000000100000000800000810000000000008100000000000100000000800001010000000000008000000080000001000000000001800000008000008000000000000101000000800001408000004000000000000000000100800000400000400000000000014000000040000000800000000000400000004000010080000000000100000000400000408000000000004080000000000100000000400001008000000000004000000040000000800000000001400000004000004000000000000100800000400000200000002000010040000000000100000000200000204000000000000040000000000120000000200000200000000000010040000020000000000000000000e03800001c0100c0200000100000000000000000008020000010000040000000000000c00000001000000020000000000040000000100000802000000000008000000010000040200000000000402000000000008000000010000000200000000000c0000000100000400000000000008020000010000020000000080000801000000000
  | 13 => 0x210000008000001000000000000030000000800000010000000000001000000080000021000000000000200000008000001100000000000011000000000000200000008000002100000000000010000000800000010000000000003000000080000010000000000000210000008000002880000040000000000000000000208000004000000800000000000028000000400000008000000000000800000040000020800000000000200000004000000880000000000008800000000000200000004000002080000000000008000000400000008000000000002800000040000008000000000000208000004000002440000020000000000000000000204000002000000400000000000024000000200000004000000000002000000020000004400000000000044000000000002000000020000002000000100000202000000000002000000010000002200000000000022000000000002000000010000000200000000000220000001000000200000000000020200000100000000200000100801c1800000c0000001800000c00001c0200000100801c000000000000001a00000d0080000000000000001c1a00000d0080000000000000001a1500000a804
  | 14 => 0x4000000000000200040008000001c00000000000000003800700001000000000000001c003800700001180020004000000000000000000010002000400000080000000000001800000040000000002000000000080000004000001000200000000010000000400000080020000000000800200000000010000000400000100020000000000800000040000000002000000000180000004000000800000000000010002000400000140010002000000000000000000010001000200000040000000000001400000020000000001000000000100000002000000400100000000004001000000000100000002000001000100000000004000000200000000010000000001400000020000004000000000000100010002000000c000800100000000000000000000c0000001000000000080000000004000800000000080000001000000800080000000004000000100000000008000000000c000000100000040000000000000800080010000003800000000000001900000c820000000000000000039900000c820000000000000000035480000a41000000200000104002cc000006000002c00000000000000c20000610400310000008000000000000000000
  | 15 => 0x4020000000000400000040000004002000000000004000004000000000200000000004400000400000004000000000000400200040000000000200040000838018003000000380000000000000001a003400008000000000000003801a0034000083400000000000000015002a000042c0000000000000000c801900002000000000000002c00c8019000023001000200000000000000000000200100020000001000000000000030000002000000000100000000002000000200000010010000000000100100000000002000000200000020010000000000100000020000000001000000000030000002000000100000000000002001000200000028008001000000000000000000002000800100000008000000000000280000010000000000800000000020000001000000080080000000000800800000000020000001000000200080000000000800000100000000008000000000280000010000000800000000000020008001000000240040008000000000000000000024000000800000000040000000002000000080000004004000000000040040000000002000000080000020004000000000040000008000000000400000000024000000800000
  | 16 => 0x4c06080c1000106010002000000000000000000000401000200000002000000000000060000020000000001000000000002000002000000040100000000000400000200000002010000000000020100000000000400000200000004010000000000020000020000000001000000000006000002000000020000000000000401000200000005008001000000000000000000000400800100000001000000000000050000010000000000800000000001000001000000040080000000000400000100000001008000000000010080000000000400000100000004008000000000010000010000000000800000000005000001000000010000000000000400800100000004804000800000000000000000000400400080000000800000000000048000008000000000400000000000800000800000040040000000000400000080000000804000000000008040000000000400000080000004004000000000008000008000000000400000000004800000800000008000000000000400400080000004402000400000000000000000000400200040000000400000000000044000004000000000200000000004000000400000004020000000000
  | 17 => 0x8000020000000021000000000000210000000000008000020000000001000000000000a00002000000002000000000000081000200000000908001000000000000000000000080800100000000100000000000009000010000000000800000000000100001000000008080000000000080000100000000108000000000001080000000000080000100000000008000000000009000010000000010000000000000808001000000008840008000000000000000000000804000800000000800000000000088000080000000004000000000000800008000000080400000000000800000800000000840000000000008400000000000800000800000008040000000000008000080000000004000000000008800008000000008000000000000804000800000008400004000000000200000000000002000000000008400004000000070000000000000001900320002000000000000000070190032000200000000000000006814802900010058000000000000000c201840004000000000000000580c2018400040000000000000006412402480008054000000000000000a101420002000000000000000540a10142000204c0000000000000006080c100010
  | 18 => 0x2800500000000d0080010040000d00000000000000288051004000000000000000000d288051004000000010002008000b180030000000001800300000000b0010002008000b00000000000000181030200800000000000000000b181030200800000000000000000ca44048802000000008001004000a9400280000000a80000000000000140828100400000000000000000a94082810040000000200040100098c001800000009800000000000000c021804010000000000000000098c02180401000c40000000000000222044401000000000000000000c622044401000000000000000000a52042408020009400000000000000a011402008000000000000000094a01140200800000000000000008c6008c0100400c2000400000000000000000000008200040000000040000000000000c00004000000000200000000000040000400000000820000000000008000040000000042000000000000420000000000008000040000000002000000000000c00004000000004000000000000082000400000000a1000200000000000000000000008100020000000020000000000000a0000200000000010000000000002000020000000081000000000000
  | 19 => 0x39c1a0000000000000038200800038c1a0000000000000038200c000000400000000000008200000000018c1a0000000000000038300c00018c020000000000000038300c008180020000000000000038300d008739000000000000000070000000073900000000000000007000800007390000000000000000720080000739000000000000008072008000071900000000000000807200c000031900000000000000807300c0000001100000000000008000000000031900000000000000907300c000031800000000000000107300c020030000000000000000107300c820073980000000000000007000000007398000000000000000720000000739800000000000000072008000071980000000000000007200c000031980000000000000007300c000031980000000000000107300c000031800000000000000107300c020030000000000000000107300c820031990000000000000007300c000031810000000000000007300c020030010000000000000007300c820000100020080000e300060000000003000600000000e0100020080000e00000000000000310062008000000000000000000e310062008000000080010040000d2800500000000
  | 20 => 0x2c00000000308000c200006100000002000000300000d800000000000002000000308000c000000000000008000000200001900000000000000a000000200001900000000000000a000000208001800000000000004a0000002080018000000000000042000000308000800000000000000a000000208001c000000000000002000000308000c0000000000000080000000000001200000000039c100000000000000038000000039c100000000000000038000800039c100000000000000038200800039c180000000000000038200800039c180000000000000038200c00039c180000000000000038300c00018c180000000000000238300c00018c000000000000000238300c008180000000000000000238300d00839c100000000000000838000000039c100000000000000838200000039c100000000000000838200800038c100000000000000838200c00018c100000000000000838300c00018c100000000000000a38300c00018c000000000000000238300c008180000000000000000238300d0080001200000000000008000000000000400000000000010800000000039c1a0000000000000038000000039c1a00000000000000382000000
  | 21 => 0x7a800000000200004d87b20c40007a800000000200004d87b30c400078800000000200004d87b30e400038800000000200004d87bb0e400038800000000300004d859b060000388000000003000041a59b060000380000000003000001a59b061000380000000003000001a59b4610000000000000030800000598461000fbc0000000000000000000000000fbc0000000000000000400000000fbc0000000000000000600000000fbc0000000000000000700000000fbc00000000000001007000000007bc00000000000001007800000006bc000000000000011068000000000080000000000001100000000006bc00000000000001906800000006bc00000000000001906800080006bc00000000000001906a00080006bc00000000000001906a00880006bc00000000000001906a00c80006bc00000000200001906a00c80006bc00000000200001986a00c80006bc00000000200000d86a00c80006bc00000000200000d86a00cc0004bc00000000200000d86a10cc0004bc00000000200000d86a10ec00003c00000000200000d86a90ec00003c00000000300000d800006c00003c00000000300000da00006c00003c00000000300000da00006d000
  | 22 => 0x1008000007bb0ec00000000000001108000007320e800000000000000148000007320c80000101000000000000800000000000fb80000000000000000000000000fb80000000000000000200000000fb80000000000000000600000000fb80000000000000000700000000fb800000000000004007000000007b8000000000000040078000000039810000000000004003800000000100800000000000400000000000398100000000000040838000000039810000000000004083820000003981000000000000408382008000388100000000000040838200c000188100000000000040838300c000188100000000000040a38300c000188000000000000040238300c008180000000000000000238300d0087b800000000000004107800000007b800000000000005107800000007b800000000000005107a00000007b800000000000005107a00800007b800000000000005907a00800007b800000000000005907a00880007b800000000000005907a20880007b800000000000005907a20c80007b800000000000005907b20c80007b800000000200005907b20c00007b800000000200005987b20c00007b800000000200004d87b20c0000
  | 23 => 0xfb00000000020000d987a3084000fb00000000020000dd87a3084000fb00000000020000dd87a30a4000fb00000000020000dd87ab0a4000fb00000000030000dd8783000000fb00000000000000d1a783000000fb00000000000000d1a783400000fb00000000000800d027804000007310000000000000800700000000731000000000000088070000000073100000000000008907000000007310000000000000890702000000731000000000000089070200800072100000000000008907020880000208000000000000800000000000521000000000000089072208800050100000000000000907220c800000100000000000000907320c80007b00000000100800d007800000007b00000000100800d087800000007b00000000100800d087810000007b00000000100800d087810040007b00000000100800d187810040007b00000000100800d187830040007b00000000100800d1878300c0007a00000000100800d1878308c0005a00000000100800d187a308c0005a00000000100800d507a308c0005a00000000100800cc07a308c0005a000000001008008c07a30ac00052000000001008008807ab0ac00050000000001008000807ab0ec000
  | 24 => 0xfb00000000000000990712048000fb000000000000009907120c8000fb000000000000009907320c8000fb00000000020000990620080000eb40000000020000990620080000eb400000000200009986200800006b400000000200009986a00800006a400000000200009986a00840004a400000000200009986a10840004a400000000200008d86a108400048400000000200008d86a10a400000400000000200008d86a90a400000400000000300008d80000000000040000000000000802000000000fb00000000000000400000000000fb00000000000000400400000000fb00000000000000400600000000fb00000000000000c00600000000fb00000000000000c00700000000fb00000000000000c80700000000fb00000000000000c80700040000fb00000000000000c80710040000fb00000000000000c90710040000fb00000000000000c90712040000fb00000000000000d90712040000fb00000000000000d907120c0000fb00000000000000d907120c8000fb00000000000000d907320c8000fb00000000020000d90722080000fb00000000020000d907a2080000fb00000000020000d987a2080000fb00000000020000d987a2084000
  | 25 => 0x3c01f800000000000000020000003c01f8000000000000000300000000020000000000000810000000001c01f800000000000000038000001c01f800000000000000038000081c01f80000000000000003c000081c00f80000000000000003c0000c00020000000000000408000000000c00f80000000000000003e0000c0c00c80000000000000003e0000d0c00080000000000000003e0000fb040000000000001810000000000b040800000000001810000000000b040800000400001810000000000b040a00000400001810000000000b000a00000500001810000000000b000a00000500001810100000000b000a00000500001810300000000b000a000005000018103020000000000a00000d000000100000000000040000000000001008000000000fb00000000000000000000000000fb00000000000000000400000000fb00000000000000000600000000fb00000000000000800600000000fb00000000000000800700000000fb00000000000000810700000000fb00000000000000810700008000fb00000000000000810702008000fb00000000000000890702008000fb00000000000000890702048000fb00000000000000890712048000
  | 26 => 0x3c01a000000000000018021000083c01a000000000000018031000083c01a000000000000018035000082c01a000000000000018037000082c01a0000000000000180370000924018000000000000058037000090001800000000000005803f000090000800000000000004803f0000d2c01e000000000000018026000002c01e000000000000018026000082c01e000000000000018036000080c01e00000000000001803e0000800400800000000002000000000000c00e00000000000001803e0000c0c00c00000000000000803e0000d0c00000000000000000803e0000f3c21a000000000018000000000003c21e0000000000080000000000000200000000000008010000000003c01f000000000000000000000003c01f000000000000000008000003c01f000000000000000008000083c01f000000000000000028000083c01f000000000000000038000083c01f00000000000000003c000083c01f00000000000000003e000080c01f00000000000000803e000080c00f00000000000000803e0000c0c00c00000000000000803e0000d0c00000000000000000803e0000f00200000000000010040000000003c01f80000000000000000000000
  | 27 => 0x54000000000051000a10142000000000100000000000002800000000540008000000400008200000000054000800000040000c200000000000001800000040000c200000000000001800000041000c000000000000021800000041000c0000000000000210000000510008000000000000001800000041000e000000000000001000000051000a0000000000540008000000400008300000000054000800000040000c300000000054000800000040000c301000000054000800000040000e301000000054000800000040000e301020000054000800000041000e101020000054000800000041000e101420000054000000000051000a10142000003c01a000000000000000000000003c01a000000000000010000000000000280000000000001000000000bc40000000000001800000000000bc40200000000001800000000000bc40a000000000018000000000003c41a000000000018000000000003c41a000000000002000000000003c01a000000000000008000000003c01b0000000000000000000000000011000000000000040000000003c01a000000000000018000000003c01a000000000000018001000003c01a00000000000001800100008
  | 28 => 0x5c010000000000001880100000005c010000000000000c80100000005c000000000000000c20100000005c000000000000000c20180000005c000000000000000c20184000005c000000000040000c20184000005c000000000040000c28184000005c000000000040000e28184000005c000000000040000e28185000005c000000000040000e38185000005c000000000040000e381c5000005c000000000040000e381c7000005c000000000050000a381470000054000000000051000a10142000007c018000000000000800000000007c018000000000001800000000007c018000000200001800000000007c018000000200001800100000005c018000000200001820100000005c018000000200001820100000085c018000000200001820104000085c018000000200001c20104000085c018000000200001c20184000085c018000000300001c20184000085c000000000040000c20184000005c000000000040000c28184000005c000000000040000e28184000005c000000000040000e28185000005c000000000040000e281c5000005c000000000050000a28145000005c000000000050000a38145000005c000000000050000a3814700000
  | 29 => 0xfe00000000000000800000000000fe00000000000001800000000000fe00000000000001800200000000fe00000000000001800300000000fc00000000000001880300000000fc00000000000001c80300000000b800000000000001c10300000000b800000000000001c10302000000b800000000800001c10000000000a800200000800001c10000000000a8002000009000014100000000000000a000009000014100000000000000a00000d00000010000000000a800200000900001418000000000a800200000900001418080000000a800200000900001418280000000a800200000900001418281000000a800000000900801408281000000b800000000000001c12000000000b800000000000001c12200000000b800000000000001c12300000000b800000000000001c12302000000b800000000800001c12302000000b800000000800001c12382000000b800000000800001c1a382000000b800000000800001c1a382400000b800000000800001c1a383400000b80000000090000141a2834000003800000000d0000001a0034000007c010000000000000800000000007c010000000000000800100000007c01000000000000180010000000
  | 30 => 0xe00900000480000300001b400048601900000000000000001b400048001900000000000000003b400048000000000000000000003b400248e009000004800003100000000000e009000004800003100200000000e009000004800003100600000000e009000004800003100620000000e000000004820003100620000000fe00000000000000000000000000fe00000000000000000400000000fe00000000000001000400000000fe80000000000001000400000000fe80000000000001000500000000fe81000000000000000500000000fe89000000000000000500000000da88000000000000002500000000d888000000000000002500040000988800000000000000251004000088880000000000000025104400008880000000000000002510440040888000000000000000251844004088c000000000000000251844004000c00000000000000025984400400000000000000000000598441040888000000000000040251044004088800000000000004025184400400080000000000000402598440040000000000000000000059844104000080000000040000020000000003c012000000000000000000000000080000000000001010000000000
  | 31 => 0x3c0000000000090001d803b000002c00000000000d0000c801900000fc01000000000000000190001040fc01000000000002000190001040fc01000000000002000590001040fc01000000000002000590401040fc01000000000002000598401040fc01000004000002000190401040fc09000004000002000190401040f8090000040000020021904010409800000000000000802180401000f889000004000002002190400040f889000004000002002192400040f889000004000002002192400048f889000004020002002190400040f889000004000002102190400040f889000004000002500180000000e0890000040000031000000000006009000000000000000012400248601000000000000000001240024800010000000008000020000000000000000000000000000032400248000000000000000000003a400248b981000000000000400180000000f8c9000004000002002190400040f8c9000004000002002192400040b9c1000000000000000180000000e8c9000004000003002012400040e8c900000400000300201a400040e84900000480000300201a400040e80980000480000300201a400040e00980000480000300201b400040
  | 32 => 0x3c0000000000080001a000400000340008000000080001a000000000000018000000080001a000000000000018000000090001800000000000005800000009000180000000000000500000000b00010000000000000018000000090001c0000000000000080000000d0000c0000000003400080000000800013000000000340008000000080001b000000000340008000000080001b002000000340008000000080001b0022000003400080000000900019002200000340008000000090001d002200000340008000000090001d002a000003400000000000b00015002a0000000004000000000000110000000003c000000000000000128004000003c0000000000000001a8004000003c0000000000000001a8024000003c0000000000000001a8034000003c0000000000080001a8004000003c0000000000080001a8005000003c0000000000080001b8005000003c0000000000080001b8007000003c0000000000090001980000000000004000000000000088000000003c0000000000090001d8000000003c0000000000090001d8002000003c0000000000090001d8003000003c0000000000090001d8013000003c0000000000090001d803300000
  | 33 => 0x440e000000000000001818700041000e00000000000000181c700041000a00000000000000101c7000515c003000000000000000104000405c083000000000000000104000405c0c3000000000000000104000405c0c3000000000000000184000404c0c3000000000000000186000404c0c300000000000000818600040440c300000000000000818700040440c100000000000000818700041440e100000000000000818700041000e10000000000000081c700041000a10000000000000001c70005100081000000000000200000000004c003800000000000000106000404c083800000000000000106000404c04380000000000000010600040440438000000000000001070004000040800000000000200000000004402380000000000000010700040440a3800000000000000107000400000200000000000080000000040000a380000000000000014700040000a380000000000000014700041000a38000000000000001c700041000e18000000000000001c700041000608000000000000001c7000613c000000000000000120004000003c000000000000000120024000003c0000000000000001a0024000003c0000000000000001a003400000
  | 34 => 0xfc00000000000002802010000040fc00000000000002802010400040fc01000000000002802010400040fc01000000000002802012400040e009000000000002802012400040e009000000000002800012400048e009000000000003800012400048e009000004000003800012400048e009000004020003800000000000e0090000048200030000000000000080000000100000000000000000008000000010000040000000000000c0000000100000000000000000900001000000000000000000000088000080000000000000000000005000001000000000000000000000fc00000000000000000190001040fc00000000000000000190401040fc000000000000000001984010407c000000000000000100184000405c002000000000000000184000405c082000000000000000184000405c0c2000000000000000184000405c0c2000000000000010184000404c0c2000000000000010186000404c0c200000000000001818600040440c200000000000001818700040440c000000000000001818700041440c000000000000021818700041000c00000000000002181c700041000400000000000002081c700061440e000000000000001810700041
  | 35 => 0xd4000000000000028a1010000000d4000000000000028a1014000000d4000000000000028a1014200000d4000000000020028a1014200000d4000000000020028a1414200000d4000000000020028a1514200000d400000004002002821504200000d400000004002002a21504200000d400000004002002a21544200000c4000000040820022204440000000008200000004000000000000000fc00000000000000000000000040fc000000000000000000100000405c002000000000000000100000405c002000000000000000104000405c082000000000000000104000405c082000000000000010104000405c082000000000000010184000405c0c2000000000000010184000404c0c2000000000000010186000404c0c200000000000001818600040440c200000000000001818700040440c000000000000001818700041440c000000000000021818700041000c00000000000002181c700041000400000000000002081c700061fc00000000000000002000000040fc00000000000000002080000040fc00000000000000002090000040fc00000000000000002190000040fc00000000100000002010000040fc00000000000000802010000040
  | 36 => 0xfc00000000000002000000000000d4000000000040020000000000000008000000004000000000000000d400000000000002080000000000d400000000000002080400000000d400000000000002080500000000d400000000000002080510000000d400000000000002880510000000d4000000040000028800000000000002000004000002880000000000000210000400000288000000000000021000040020028000000000000002100004002002a00000000000000200000408200220000000000000221000040020028000000000000020100005002000800000000000d4000000000000020a0000000000d4000000000000020a0010000000d4000000000000020a0410000000d4000000000000020a0510000000d4000000000000028a0510000000d4000000040000028a0000000000c4001000040000028a0000000000c4001000040020028200000000000020000000000002020000000000c400100004002002a20000000000c400100004002002a20004000000c400100004002002a20404000000c400100004002002a20444000000c4000000040820022204440000000080000000000002080000000000d4000000000000028a1000000000
  | 37 => 0xf808000000000006023400200020f808000000000006023400200060f808000000000006023404200060f808000000000006023484200060f808000000000006023584200060f808000000000006023594200060f808000000000006023594600060f80800000000000602359c600060f80800000000010602359c600060f80800000000010602359c601060f808000004000106023194601060f88800000400010602319460006078080000000001040330146000207808000000000104033016600020780800000000010403b016600020781800000000010403b016600020781000000000010403b016600220781000000000010403e016600220781000000000010403e017600220381000000000010403e037600220380000000000010401e0376002a0380000000000010001a037e002a00000000000000900000036a002a00000000000000d00000000000000000000000010010000000000000000000000001001000000000008000000000000000000000014600061000000000000000000001c600061000000000000000000001c70006100000000001801000000000000004002000000000004000000000000fc00000000000000000000000000
  | 38 => 0x5800000000000000080000400040580000000000000008001040004058000000000000000820104000405800000000000000082018400040f808000000000000000000000000f808000000000004000000000000f808000000000004020000000000f808000000000004020004000000f808000000000004020084000000f808000000000004020184000000f808000000000004020194000000f808000000000004020194000040f808000000000004021194000040f808000000000000021194200040f808000000000000001194200060f808000000000000002194200060f808000000000000002194600060c208000000000000000194600060c20800000000000000019c600060c208000000000100000198400040020800000000010000059840004002880000000001000005984000400288000000000000000598401040180020000000000000101420006018002000000000000018142000600000200000000000001814600060f808000000000002002000000000f808000000000002002400000000f808000000000006002400000000f808000000000006022400000000f808000000000006023400000000f808000000000006023400000020
  | 39 => 0xb800000000100001810302000000b800000000900001810000000000b800000000900001c10000000000d000000000000002880000040000d000000000000002880100040000d000000000000002880110040000000000000410400000000000000098000000000000008001804010000000200000000000800000001000f880000000000000010000000000f880000000000000090000000000fa8000000000000001000000000030010000000040040800004000013001000000004004080000600001100100000000400408000260000110010000000040041800026000010001000000004800180000000000000000000002480000000000000010000000200000040000000000001001000000000004000002600009100100000000000400000360000900010000000000000010036000090001000000000000001003700009000000000000000000000370000d0000000000000000000003f0000d0001000000000400001000000000580000000000010008018000000058000000000001000801800010005800000000000100080000400000000000000000410000000000000000000000000061000000000000000000000000004100000000000020
  | 40 => 0x70000000000100000d800900020070000000000100000d800b00020070000000000100000d801b00020070000000000100000d803200020054000000000040080020001000005400000000004008082000100000100000002000000000000000000014000000200000000000000000000000000000000000000003600009000000000000000000000360000d00000000000004000000000000090000000000000000000003e0000d0000000000000000000003f0000d00000000000040000000000002080000000000900800000000000000f800000000000000000000000000f800000000000000080000000000f8000000000000000800004000001800000040000000000000000000f800000000004000000000400000f800000000004000000100400000f800000000004000000180400000f800000000004000080180400000f800000000004000080180400001f800000000004004080180400001f800000000004000090180400000f800000000004000090182400000f800000000004000890182400000f800000000104000890102000000f800000000100000890102040000fa00000000100000810102000000b800000000100001810102000000
  | 41 => 0xf010000000004000880000001000f010000000000000880000040000f21000000000000080000000000002100000000000010000000000000000000004004000000000001000f310000000000000800000000000f310000000000000800200000000f310000000000000800300000000f000000000104000810000400000f000000000104000890000400000f000000000104000890000440000f200000000104000890000400000f200000000104000890400400000f200000000104000890400400001f200000000104008890400400001f200000000104008892400400001f200000000104008892400600001f200000000104008892500600001f200000000104008892502600001f200000000104008898502600001f200000000104000890503600001f200000000104800890500000000f200000000100800890500000200f200000000000000890500008200f210000000000000810500008000f310000000000000800500000000b000000000000001810000008000b000000000000001810002008000b000000000000001810102008000700000000000000019000000020070000000000000001900020002007000000000000000190012000200
  | 42 => 0xf000000000004008002000600000f000000000004008002100600000f000000000004008082100600000f000000000004008082100600001f000000000004008082100700001f00000000000400c082100600001f000000000004008092100600001f000000000004008092102600001f000000000004008098102600001f000000000004000090103600001f000000000004800090100400000f000000000004000090100400200f010000000004000090100400000f090000000000000090100000000f290000000000000010100000000f390000000000000000100000000f390000000000000000500000000f000000000004000800000400000f000000000004000880000400000f000000000004000880000400001f000000000004008880000400001f000000000004008882000400001f000000000004008882000600001f000000000004008882000700001f00000000000400c882000600001f000000000004008892000600001f000000000004008892002600001f000000000004008898002600001f000000000004000890003600001f000000000004800890000400000f000000000004000890000400200f010000000004000890000400000
  | 43 => 0x500800000000000402001060004140080000000000040210106000410008000000000000021014600041f200000000000000010000400000f200000000000008010000400000f200000000000008010010400000f200000000000008010010400040f200000000000008010018400040f200000000000008050010400040f200000000000008052010400040f200000000000008052110400040f200000000000008052510400040820000000000000815251040004082000000000000080c251040004082000000000000080c251840004082000000000000088c25184000408200000000000008cc05184000408200000000000008440518440040020000000000000044059844004000000000000000000005984600400280000000000000080510400040028000000000000008051840004002800000000000000805184010400000000000000000000518441040f210000000000000000000000000f210000000000000000400000000f210000000000000000500000000f290000000000000000500000000f390000000000000000500000000f000000000004000000000400000f000000000004008000000400000f000000000004008002000400000
  | 44 => 0x146000410000000000002000000000000041f000000000000002190000000000f000000000000002990000000000f000000000000002990400000000f000000000000002990410000000f000000000000002990510000000f000000004000002990400000000f000000004000002990420000000f000000004020002910420000000f000000004020003910420000000f000000004020003910620000000e0000000048200031006200000000100000000000002100000000000601000000000000009001240004800100000000000000900324000487008000000000008010000400040700800000000000801000240004070080000000000080100124000407018000000000008010012400040701800000000000800001240024050080000000000080000324002405008000000000808000000400040000000000000090000000000000000000000000009000000000000045008000000000008000000400041500800000000000800000060004150080000000000080000005000410400000000000008000000100000500800000000000400000040004150080000000000040000006000415008000000000004000010600041
  | 45 => 0xf001000000020002180120400000f001000000020002180122400000f00100000002000a180122400000f001000000020002182122400000f001000000020002180122400008f001000000020002180123400008f001000000020002180123600008f001000000020102180120400000f001000000020002180120401000f0010000000200021801a0401000f0010000000200021801b0401000e0010000000200021801b0401040e0010000000200021801b8401040e0010000000200021805b8401040e0010000000200029005b8401040e0010000000200039005b8401040e001000004020003900420000000e001000004020003900620000000e000000004820003100620000000f000000000000000010000400000f000000000000000010000400040f000000000000000010000600040f000000000000008010000600040f000000000000008010010600040f000000000000008010012600040f00000000000000a010012600040f000000000000002090012600040f000000000000006090012600040f0000000000000060b0012600040f00000000000000209001660004060100000000000000900166000400000000000000800000014600040
  | 46 => 0xf00100000000000000019a401048f00900000000000000019a401048f00900000002000000019a401040f00900000002000010019a401040f0090000000200001001b8401040e0090000000200021001b8401040e0090000000200021005b8401040e0090000000200031005b8401040e009000004020003100420000000e009000004020003100620000000e00900000c020003100000000000d208000000000000000000401040d208000000000000000100401040d208000000000000000180401040c208000000000000000190401040c20800000000000000019840104002080000000000000005984010400288000000000000000598401040f000000000000000080000400000f000000000000008080000400000f000000000000008080010400000f000000000000008080010400040f000000000000008080018400040f0000000000000080c0010400040f0000000000000080c2010400040f0000000000000080c2110400040c2000000000000080c2110400040f000000000000002080000400000f001000000000002080000400000f001000000000002180000400000f001000000020002180000400000f001000000020002180020400000
  | 47 => 0x200002104802dd80000480000000200002104802dd80000482000000200002104803dd80000482000000200002110803d98000048200000020000a110801c180000080002000000100000008000000000000000000004a1040000003bb000000000000004a1040000003bb040000000000004a1040000003bb040200000000004a1040000003bb008200000000004a1048000003bb008200000000004a40480000003b000200000000000802000000000004000020010000000000100000000000004008000000000010000000000000f000000000000000000000000000f0000000000000080000000000001000000040000008000000000000f000000000000000000000400000f000000000000000000000600000f000000000000008000000600000f000000000000008000100600000f000000000000008000110600000f000000000000000002110600000f000000000000000002110600040f000000000000000002118600040f001000000000000002118600040f00100000000000000211a600040f00100000000000000011a600048f00100000000000000011b600048f00100000000010000011a400048f00100000000000000011a401048
  | 48 => 0x2000000400040000c04180000000200000040004000080418020000020000000400000008000000000000000000400040000004180600000000000040004000000498060000000000004000400000059806000002000000020000000400000000004000000800000008000000000000600020004000000a09001a000000600020004000400a09001a000000600020004000400a89001a000000600020004010400a89001a000000600020004010400a89001a040000600020004010400a89001b040000600020004010480a89001b040000600020004010480a89801a040000600020004010480a8d801a04000000002000001048029d800004000000002000001048039d80000400000000200000104802dd8000040000601000004000400800001a000000601000004000400804001a000000601000004000400804001b000000601000004000480804001b000000601000004000480804001b000200601000004000480004801b000200001000004000480004803b00020000002000020008025d80000000000000200002000802dd80000000000000200002100802dd80000000000000200002100802dd80000080000000200002104802dd8000008000
  | 49 => 0xe00000004000401808201b000000e00000004000401818201b000000e00000004000401818203b000000e00000004000401a18203b000000e00000004000401a18243b000000e00000004000401a90243b000000e00000004000401b90243b000000e00000004000400b90253b000000e00000004000400b50053b000000e00000004000400b50073b000000800000004800400840073b00000000000000480040000007bb00000000000000481040000007bb00000000000000481040000007bb040000c200000040000018000000000000c200000040000018080000000000c200000040000008080010000000c200000040000008080018000000c200000040004008080018000000c2000000400040000c001800000002000000400040000c04180000000200000040004000080418020000e000200040000008000000000000e000200040000008000008000000e000200040000008040008000000e000200040000018040008000000e000200040000018050008000000e00020004000001805000a000000e0002000400000180d000a000000e0002000400000080d001a000000e0002000400040080d001a000000c2000000400040000c0018000000
  | 50 => 0xe800200040000013080088000000e800200040004013080088000000e800200040004013880088000000e800000040104013880088000000e800000040104013880088040000e800000040104013880098040000e800000040104013880498040000e800000040104013080598040000e800000042104013080198000000e000000042104013080199000000e000000042104013090199000000e00000004210400309019b000000600000004210400309039b000000601000004210400300039b00000000100000421040030003bb000000600000004210400319039b000000600000004210480319039b000000600000004210480319039b008000600000004210480319039b048000600000004210480399039b048000600000004210400399039b04820000000000421040039903bb0482002800000100000000000000000000e000000040000008000000000000e000000040000018000000000000e000000040000018010000000000e000000040000018000002000000e000000040000018080002000000e000000040000018080012000000e000000040000018080013000000e00000004000001808001b000000e00000004000001808201b000000
  | 51 => 0x20000004000400008049800000002000000400040000004980400000200000040004000000598040000020000000200000000000000000002040000020000000000000000004800000800000000000000000000e000000040000002000008000000e000000040000012000008000000e000000040000012080008000000e800000040000012080008000000e800200040000012080008000000e800200040004012080008000000e800200040004012880008000000e800000040104012880008000000e800000040104012880008040000e800000040104012080108040000e800000040104012080508040000e800000040104012080509040000e000000040104012080589040000e000000040104012090589040000e00000004010401208058b040000e00000004010400200059b040000e00000004210400200019b000000e10000004210400200019b000000610000004210400200039b000000611000004210400200039b000000601000004a10400000039b000000e000000040000003000008000000e800000040000003000008000000e800000040000003000088000000e800000040000013000088000000e800000040000013080088000000
  | 52 => 0xe200000000000010000000000000c200000000000010000000400000c200000000000110000000400000c200000000000010000000400040c200000000000018000000400040c200000000000018000008400040c200000000000018040000400040c200000000000018042000400040c2000000000000180c2000400040c2000000000000080c201040004082000000000000080c241040004082000000000000080c241044004000000000000000100000004000010000000000000018000000400001000000000000001800200040000100000000000000180020006000010000000000000018002000700001000000000000001c002000700001000000000000001c002800700001000000002000000000000040000100000000000000000007320c02000800000000000010000000400000e000000040000000000000000000e000000040000010000000000000e000000040000010080000000000e000000040000010080010000000e800000040000010080010000000e800000040000010080090000000e800200040000000080090000000e800000040004000080090000000e000000040004000080098000000c200000040004000080098000000
  | 53 => 0x1060006140000020000000200000000000000000000200000000000010000200000000000000003800200240000800000000000000380120024000080000000000000038012003400008e000000000000000000000000000e000000000000010000000000000e000000000000010080000000000e000000000000010080010000000e000000000000010090010000000e000000000000010090012000000e000000000000010090012400000e000000000000018090012400000e000000000000118090012400000e00000000000011009001a400000e00000000000011009001a401000e00000000000011009001a401008e00000000000001009001a401048e00000000000001018001a401048e00000000000001018003a401048e000000000020010180038401040e000000000020012180038401040e000000000020012180438401040e000000000020012900438401040e000000000020013900438401040e000000000020003100538401040e000000000020003100738401040e0000000000200031007b84010400000000008020000000598401040000000000c020000000000000000e200000000000000000000000000
  | 54 => 0x200030028008038400048000000020003002800803840004a0000000000000028008001000002000000001000000000000100000200000000000000025480000801000000000000000003548000080100000000000000000354800008410000000000004000000000000801000000000000010200000000000000000000000001120000000000000000000000000102000000000000100000000000000028008001100002000000000000002c008001100002000000000000002c008801100002000000000000002c00c80110000200000004000000000000102000004000001000000000000000000000400000100000001000000000000000000000000000000000100000410000000000000000000010000061000000000000000000001040006100000000000000000000106000610000000000000000000020000240000000000400400000000000000000000000000000000000300002400000000040000000000010000040000000100000000000002000020000000000000000000000304002400000000000000000000032400240000000000000080000001040004000000000000000000000104000410000000000000000000010400061
  | 55 => 0x40000000048200200800384810484000000004820020180038481048400000000482002218003848104840000000048200221820384810484000000004820022982038481048400000000482002398203848104840000000048200239c20384810484000000004820023dc203848104840000000040200225ca038480048400000000403002018a038400048500000000003002008a038400048500000000003002008a03840004a000000000003002800803840004a000000010003000000003840004800008000008000018020000010080000800000800001c020000010080001800000800001c02000001008000000000400003018803000000000000000040000301880300000400000000004000030188030400040000000000400003018a030400040000000000400013018a030400040000000000400003018a030400048000000000400003818a030400048000000020400002818a030400048000000020400002a18a030400048000000020400002a98a030400048000000020400002a58a030400048000000020400002a548030400048000000020400002a548038400048000000020402002a548038400048000000020002002a548038480048
  | 56 => 0xc000000004020020100038481048c008000000020020100038481048d008000000020020100038481048d009000000020020100038481048100100000002002210003848004800000002000200221000384800480000800200020020000038400048000000030002000000003840004800008000000000200000010000000000000200000022108030080040000000020000002310803008004000000002000001231080300800400000000200000023108030080048000000020000002310803048004800000002000000231080384800480000000200020023108038480048000000020002002314803848004800000002000200225480384800480000000200030020008038400048000000020003002000803840004a000000000000002000800100000240000000040000200800000000004000000004000020080000000040400000000400002008001000004040000000040001200800100000404000000004000120080010000048400000000400002008001000104840000000040000200800104010484000000004000020080018401048400000000400002008003840104840000000040200200800384010484000000004020020080038481048
  | 57 => 0xc0000001000040020807300c0000c0000001000040020807300c0001c0000001000040028807300c000100000001000040100007300c000100000001400040000007300c000000000001400040000007320c0000000000014002400000000200000000000002000000000004300c000000000002000000000005300c000000000002000000000007300c000000000002000200000007300c0000800000800000000000000000000080000080000000080000000000000000000040000000000100001000000000000000000000041004004000000000000000000005100400400000000000000000000510440040000000000000010000051044004000000000000001000005184400400000000000000000000518441040c000000004000000000000000000c000000004000000000010000000c000000004000020000010000000c000000004000020000030000000c000000004000020100030000000c000000004000020100030000040c000000004020020100030000040c000000004020020100030080040c000000004020020100030480040c000000004020120100030480040c000000004020120100038480040c000000004020120100038481040
  | 58 => 0xc00004000000000000000000000000000001080000000004b804000000000001080000000006b8040000400000080000000000000000000000000001084000000004380400000000000108400000000438040200000000010840000000043a04020000000001484000000004380402000000000148404000000438040000000000010a400000000028000000c000000100000000000000080000c0000001000000000000000c0000c0000001000000000000100c0000c0000001000000200000100c0000c0000001000000000000300c0000c0000001000000000000b00c0000c2000001000000000000b00c0000c2000001000000000000b00e000000000001000000000004b00e000000000001000000000004380e000000000001000040000004380e0000000000010000400000041a0600000000000100000000000002400000c000000100000002000000080000c0000001000000020000000c0000c0000001000000020000100c0000c0000001000000220000100c0000c0000001000000020000300c0000c0000001000000020004300c0000c0000001000000020006300c0000c0000001000000020007300c0000c0000001000040020007300c0000
  | 59 => 0xc0000000000000201000b8040000c0000000000000201004b8040000c0000000000040201004b8040000c0000000000040201804b8040000c0000000000040201804b8040001c0000000000040201804b9040001c0000000000040201884b9040001c0000000000040201c84b9040001c0000000000040281c84b9040001c0000000000040285c84b9040001c0000000000042005c84b9040001c0000000000040005c84b9040101c0000000000040025c8039040101c000000008004002080039040101c000000008004002880039040101c0000000000040028800390403010000000000004010000039000301000000000000401000003b000301000000000000481000003b00030102000000000000001004a900010002000000000000001004a902010000000000000000000004a90a010000000000000000000006a90a01000200000008000000100000000000c000000100000000000000000000c000000100000000000400000000c000000100000000000408000000c000000100000000000408040000c000000100000000000418040000c000000100000020000418040000c000000100000000000438040000c0000001000000000004b8040000
  | 60 => 0x800000000800006000002000000080000000080000600000a000000080000000080000601000a000000080000000080000620000a000000080000000080000200004a000000000000008080000000004a0000000000000080a0000000000200000000000000800000000000020000100000000000a01000000000000000080000000080000200000280000008000000008000060000028000000800000000800006010002800000080000000080000620000280000008000000008000060000428000000800000000800006000022800000000000000080000600002a800000000000001080000000002a800000000000001080100000002800000000000000008410000000000000000000000000000006000002900000000000000000000601000290000000000000000000060108029000000000000000000006014802900000000000000000000681480290000000000000000010028008001000000c000000000000000000000000000c000000000000000000080000000c000000000000020000080000000c0000000000000200000a0000000c0000000000000201000a0000000c0000000000000201000b0000000c0000000000000201000b0040000
  | 61 => 0x80000000000001000000002008000010000000000000000000000800000182600000000000040000080000018260000000000004000408000001826000000000080400040800000182600000000048040004080000018260000100004804000408000001806000110000480400040800000180600001000048040104080000100000000100000000000000000001400002000000000000000000000081800000000041000010200000008040000000000100000000000000800000000000010000040000000081800000000041004010200000008180000000004100401120000000c180000000004100401120000000c380000000004100401120000000818002000000410040112000000081800200000041004019200000008100020000004100403920000000810006000000010000392000000000000100000000000010200000008100044000000100003120000000850004400000010000312000000085000440000001000031300000008300044000000100003130000000830004c000000100003130000000420004c000000100003130000000420004c0000001000039300000008000010000000001000008000000008000020000020000000
  | 62 => 0x314c100800000700000200000000300c10080000070200020000000000000000000000000003fb8000001902000000000000c003028000001902000000000080c003028000001902000000000480c003028000001902000000000580c003028000001906000000000580c003028000001906000000000580c003428000001906000000000580c003528000001906000000000580c003d28000001b06000000000580c003d20000001b06000000000580e003d20000000300100000000000e003d20000000200100000000000a003da00000000001000000000000003de00000000000000000000000003df00000000000000200000010000020000000000000020008001000002000000280a000000000280004100000000280a000000000680004100000000280a000200000280000100000000280a000200000680000100000000280a00020000068100010080000200000000200000000000000000000000400200000000000000000000000040020000000000040000000000004402000000000000000000800000000000100000000100000000010000020000000000000000000001000002000000001000000000000110000200000000000000
  | 63 => 0x800000390a000000000200800300800000390a000000000280800300800000390a000000000280800302800000390a000000000600800302800000390a0000000007008003028000002d0e0000000002000001008000002d0e00000000020000014000000008000000000000100000408000003d0e0000000002000001008000003d0e0000000002000003008000003d0e0000000002000003408000003d0e0000000002800003408000003d0e0000000002800003428000003d0e0000000002800003528000003d0e0000000002800003d28000003d0e0000000006800003d20000003d0e0000000007800003d20000001d060000000005804003d200000019060000000005804003f20000001b060000000005804003f200000003001000000000004003f200000000001000000000000003fa00000000800000000002000020000000003148000000000700000102000000314c000000000700000102000000314c000000000700000302000000314c000000000700000342000000314c000000000700000352000000314c0000000007000003d2000000314c1000000007000003d2000000314c1000000007000003d3000000314c1000000007000003f3
  | 64 => 0x554050820000000000100000000000004002000000000000060000000000003020000000000006000000000000303000000000000680000000000030300000000000068000000000003130000000000006800000000000393000000000a440000000500040102000000000a440000000500040112800000290e000000000200000100800000290e000000000280000100800000290e000000000200000102800000290e000000000200000112800000290e000000000200000180800000290e0000000002040001800000000009440000000500040102000000000964000000050004010200000000096400000005000401120000000009640000000500040192000000000964000000041004019200000000096400000004100403920000000001640000000410048392000000000164400000000004839200000000016448000000000483920000000001344800000000048392000000000134480000000004839300000000012848000000000483930000000001084c00000000040393800000290e000000000200800100800000290e000000000200800140800000290a0000000002008003400000000800000000000010000040
  | 65 => 0x8000000000000000000408060000800000000000000000050806000000000000000000400005080600000000000000000040000418060000000000000000404000041806000000000000000040400000104000000000000000004040080010400000000000000000004008001040000180000008080000200000000001008000002808000020000000000100800000280800002000020000010080000008080000200004000001008000000808000020000480000100800000080a000020000000000100800000280a000020000000000100800000280a000020000200000100800000280a000020000300000100800000280a000020000380000100800000280a000020000780000100800000280a000020000780000102800000280a400020000780000102800000290a400000000780000102000000080a400000000580040102000000080a400000000590040102000000080a400000000590040302000000080a404000000590040302000000000a40400000059014030200000000000040000005901407020000000000004000000550040302000000000000000000055004002000000000000000000005500500200000000000000000000554050020
  | 66 => 0x6000003000000080003600000000200001300000000000360000000020000040000000000000000000002000004000000002000000000000000001300000000000364000000000000130000000000036c00000010000020000000000000000000001020002000000000000000000000022000040000000000000004000000000000100000002000000000000400000000000008000010000000320000034800000c000360000000320000034800000c000368000000320000034804000c000368000000220000034804000c200368000000220000034804000c2003e8000000020000034804000ca003e8000000000000034804000c0003ec000000000000004804000c000010000000000000004804000c100010000000000000004c04000c100010000000000000004c04080c1000100000001000002000000000200000000000000088040000000000000000000000090080000000000000000000002000008000000004000000000000000100000000000002040000000000000000480000184000400008000000000040000010000000000000000000004808001840004000000000000000480c001840004000000000000000580c0018400040
  | 67 => 0x80000020080000200006000001008000002008000020000700000100800000200800002000078000010080000020000000200007880001008000002000000020000789000100800000200000002000878900010080000020000002200087890001008000002000000228000789000100800000200000022800078900410000000000000000280003830040000000000040000000000383004000000000004000080000038300400000000000401008000003830040000000000000000028000002400000000000000000003800000240000000000000000000380020024000000000000000000138002002400000100000000000002000000200000080000022000002080004080001008000003200000208000408000100000000220000000000001000000080000032000002080004080001208000003200000208000408000124800000320000020800040900012480000032000002080005090001240000003200000248000509000124000000320400024800000900012400000032040002480000090003240000003200000248000009000364000000320000024800000940036400000002000002000000014000050000003200000348000008000360
  | 68 => 0x3800000000000006f0000000000000060000020000080000000000000006000002400008004000000000000400000040000000000000000000064000020000080000000000000006400002400008000000000000000640000248000800000000000000064100024800080000000000000006412002480008000000004000000000000200000800000001040000000000008000000000000010000006000002200000000000001400000600000220000008000040000000040000000000000000000200000000000020008000000000000400008600000220000000000000040000870000022000000000000004000087001002200000000000000400008701100220000000000000040000870190022000000000000004000087019003200000000000000000048701900320000000000001000000000000022000000800000000800002000000000000080000000080000200002000000008000000008000020000280000000000000000801002000028000000000000000080100200002800000020000000000000020000280004002800000000800002000000000010080000020080000200000000001008000002008000020000200000100
  | 69 => 0x60000021000000000000080000000000002100000080000001000000200000000000008000000100000020000200000000800000010000002000020008000080000001000000200000200800008000000100000060000020080000800000010000006000042008000080000001000000600005200800008000000300000020000520080000000000020000400000052008000000000002000000000005200c000080000001000000200000000000408000000100000060000000000040800000010000006000020000004080000001000000600002000800408000000100000060000220080040800000030000006000022008004080000003000000600002200800448000000300000060000320080044800000030080006000032008004400000003008000600003a00800440000000300c000600003a00800440000000300c100600003a00000440000000300c100600003a00000460000000300c180000003a00000460000000300c380000003800000460000000300c3800000038000004e0000000300c001000003800000080000000300c000000003800010080000000000038000000000000047000000000003800000000000004f
  | 70 => 0x80000030480000000006013001f200000030480000000007013001f2000000304c0000000007013001f2000000304c0000000007013003f2000000304c1000000007013003f2000000304c1000000007010003f3000000304c100800000701000200000000300c10080000070200020000000008000000000000100000408000000000004000000004000102800000000000404000000400010280000000000040440000040001028000000000004044020004000102a000000000004044020004000102800000200000404402000400010280000020000040440204040001028000000008004044020404000102000000000800404402050400010200000000080040440a050400010200000000080040440a050404010200000000080040440a001404010200000000000040440a001400030200000000000040540a001400030200000000000000540a001400002000000000000000540a10140000200000002000000000000400080000200000000000004000002000000080000000000000200000000000008000000000000060000000000000800000000000006000020000000080000000000000600002000800008000000000000060000020000000
  | 71 => 0x800000280a000000000781100112800000280a000000000781100192800000280a000000000781900192800000280a000000000785000192800000280a0000000007810001d2800000380a0000000007810001d2800000380e0000000007810001d2800000380e0000000007810001f2800000380e0000000007810003f2000000380e0000000007814003f2000000300c1000000007014003f2000000300c1000000007014003f3000000300c100800000701400200000000300c1008000007020002008000000840000000000201000000a000000840000000000201000000a00000084000004000020100000080000028400000400002010000008000002840000040000201000100800000284000004000028100010080000028400000000006810001008000002848000000000681000100800000284a00000000068100010080000028480000000006010001028000002848000000000601100102800000284800000000060110011280000028480000000006011001928000002848000000000601900192800000284800000000060510019280000028480000000006051001d280000030480000000006051001d280000030480000000006051001f2
  | 72 => 0x300c001200000702000160000000300c001200000702000360000000000080120000000000036000000000008013000000000003600000000000800400000000000000000000000080040000000000080000000000000000400000080000100000000000000048000008000010000000000000004800000c00001000000000000000400000090001020000000000000048000009000102000000000000004800000900001208000000000000400000080000000000000000000048000008100010000000000000004800000c100010000000000000004c00000c100010000000000000004c02000c100010000000000000004c06000c100010000000000080080000000000000000000000008008000000000010008000000800000000000201000000a000000800000000000201000000a00000080000004000020100000080000028000000400002010000008000002800000000000601000000800000280800000000060100000080000028080000000007010000008000002808000000000781000000800000280a000000000781000000800000280a000000000781000100800000280a000000000781000102800000280a000000000781000112
  | 73 => 0x8000002008000040000789000100800000200800004800078900010080000020080002480007890001008000002008000248000789004100800000000800024000078b004100800000000800404000078b004000800000000800404008078b004000800000000800404008078b004001800000000800404008078b044001800000000800404008079b044001800000000000404008079b0442010000000002004040080393044201000000000200401000038304420100000000020048100003830440010000000000100810000383004001800000000000020000020800014080000000000002400002080001408000000000001240000208000140a000000000001240000208000140800000200000124000020800014080000020000012400006080001408000002000001248000608000140800000000000124800020a00014000000000000000480000180000408000001000001200000202000140a000001000001200000202000140a0000010000012400002020001408000003000001240000202000140800000300000120000060200014080000030080012000006020001400000003008001200000702000140000000300c001200000702000140
  | 74 => 0x601000004000a8100000039002036010000040008c100000039000036010000000008010000000a000006010000000008004000000800000201000000000800402000080000000000080000000000001004000002000008000000000000028000100200002800000000000002800010020000280000000000000280801002000068000000000000028080100000006800000000000002908010000000680000000000000290841000800000000000000000080000000080000000000008000008000000000000200080000000000200000006000002000000000000000000000200000000000000000020000000020000000000000800002000000008000000000000000000000000000a000000000000000000000000000a0000000000000000002000000002000000100000000000000000000a0000200000000000000000000008000000000000000000201000000a000000000000000000201000000a000000000000040000201000000800000200000004000020100000080000020000000400006010000008000002008000040000601000000800000200800004000070100000080000020080000400007810000008000002008000040000789000000
  | 75 => 0x6810068040110c908001260880016810068040110c908001270880016810068040100c908001270880036810068040100c908001271880036810068040100c908001279880036a10068040100c908001279880036a10068040100c9080012798c0036a50060040100c9080012798c0036b50060040100c9080012798c0036b50060000100c90800124b8c0036b50060000100c94800124b8c0036b50060000100c94801124b8c0032b50060000100c94821124b8c0030b50060000100c94825124b8c0030350060000100c94825924a8c0030350060000100c94a25924a8c0030340060000100c94a25924a8c0830140060000100c94a05924a9c0830040060000100c94a01924a9e0830000060000100c94a01124a9e4830000000000100c94a0114020e4036010000040015010000002000000601000004001501008000200000060100000400150100900020000006010000040015010000002000200601000004001581000000200020060100000400158100000020002016010000040015810000003000201601000004001581000000300020360100000400158100000031002036010000040015810000003900203601000004000d810000003900203
  | 76 => 0x681000004001401000003a800200681000000000401000003a800210681000000000401000003e80020060100000000000100000368002046010000000000010000036a002046010000000000004000036a002042010000000000004020036a002040010000000000000024036a002040000000000000000000036a00284281000000000440000000a000000281000000000448000000a000000681000000000448000000a000000681000800000448000000a000000681000800000448000002a000000681000800001448000002a000000681002800001448000002a000000681002800001448000002a080000681006800001448000002a080000681006800001448000003a080000681006800001448000003a0c0000681006800001448008003a0c0000681006800001448009003a0c0000681006800001448000003a0c0200681006800001448000003a0c8200681006800001448000012a088200681006804001448000012a088200681006804001449000012a088200681006804001449000012a0882106810068040014490000126088200681006804011449000012608820068100680401144908001260882006810068040114c90800126088000
  | 77 => 0x681000800000000000002a000000681000800001000000002a000000281000800001000000003a000000281002800001000000003a000000281002800001000000003b000000281002800001000000003b004000000002800001000000003300404000000280000300000000130040400000028000030000000003404040000002800000000000000340400800000380000000000000034040080000038000000000000003405008281000000000400000000a000000281000000000400000000b000000281000800000400000000b000000681000800000400000000b000000681000800000400000002b000000681000800001400000002b000000681000800001400000002b000002681000800001400000002b100002681000800001400000002a800000681002800001400000002a800000681002800001400000002a880000681006800001400000002a880000681006800001400000003a880000681006800001400008003a880000681006800001400008003a8c0000681006800001400009003a8c0000681006800001400000003a8c0200681006800001400000003a8c8200681000800001400000013a800200681000004001400000003a800200
  | 78 => 0x40028000100c94a01901b0e0030000028000100c94a01101b0e4030000028000000094a01101b06c0228000000000000108001000000062800000000000090800100000006280000000000009080010200000628000000000000908001030000062800000040000090800103000006280000000000089080010300000628000000000000908001030080062800000000000090800103108006280000000000009080010390800628000200000000908001039080062800028000000090800103908006280002800000009080010390c006284002800000009080010390c006294002800000009080010390c0062940028000000090800101b0c0062940028000000094800101b0c0062940028000000094801101b0c0060940028000000094805101b0c0060140028000000094805901b0c0060140028000000094a05901b0c0060040028000000094a01901b0e0060000028000000094a01101b0e4060000028000000094a01101b06c02200000020000000000000000000020000002000000100000000000003000000200000000000000000000281000000000000000000a000000281000800000000000000a000000681000800000000000000a000000
  | 79 => 0x680000800000009010002b00000068000080000100901000230000006800008000000090100023000002680000800000009010002310000268000080000000901000239000026800028000000090100023900002680002800000009010002398000268000680000000901000239800026a000680000000901000239800026a000680000000901000339800026a000680000000901000339840026a400680000000901000339840026b400680000000901000339840022b400680000000901800339840022b400680400000901800339840022b400680400000901900339840022b400680400000901900339c40022b400680400040901900339c40022b400680400048901900339c40022b400680400048901900339c40032b400680400048901900339cc0032b400680400008901900339cc2032b400280400008901901039cc203294002804000089080010390c003294002804010089080010390c0032940028040100c9080010390c0032940028000100c90800101b0c0032940028000100c94800101b0c0032940028000100c94801101b0c0030940028000100c94805101b0c0030140028000100c94805901b0c0030140028000100c94a05901b0c003
  | 80 => 0x7107100000000000000000000000714710000002000020000000002000000280000000000000000000800000028000000000000800000080000002800020000000080000008000000280002000000008000000900000028000280000000800000090000002800028000000080000009004000280002800000008000000b004000680002800000008000000b004000680002800000008000001b004000680002800000008000003b004000680002800000008000003b084000680006800000008000003b0840002a0006800000000000003b084000280006800000000000003b0a4000180006800000000000003b0a4000000006800000000000003b4a4000000007800000000000003b4a4000000007800000000000003b4a5000000007800000000000003b4ad000000007800000000000003b4ed00000000780000040000000334cd000000003800002400000000340d00028000000000000100000080000002800000000000090000008000000280000000000009000000a000000280000000000009010000a000000280000000000009010000b000000280000800000009010000b000000680000800000009010000b000000
  | 81 => 0x380003980000008000000360d001380003980000008000000370d001380003980000008000000370d011388003980000008000000370d011388003b80000008000000370d011388003b80000008000000170d211388003b8000000c000000170d211389003b8000000c000000170d211389403b8000000c000000170d211389403b8000000c000000070d31138d403b8000000c000000070d31119d403b8000000c000000070d31119d403b8000000c000000070d33119d403b8000000c000000070d37119dc03b8000000c000000070d37119dc03a0000000c000000470d37119dc03a0000000c400000470d37119dc03a0000000c402000470d37111dc03a0000000c402080470d37101dc03a0000000c402180470d37101dc03a0080000c402180470107100cc03a0080000c602180470107100cc0180000000c6021c0470107100c80180020000c6021c0470107100c00180060000c6021c0470107100c00180060000c6221c0470107100800180060000c622140470147100000180060000c6220404701c7100000000060000c6220444001c71000000000000000000000008d37100000000000000000000000a92710000000000000000000000061071
  | 82 => 0x280001000000004008001204000028000100000000400800130400002800010000000050080013040000280001004000005008001304000028000100400008500800130400002800010040000850080013048000280021004000085008001304800008002300400008500800130480000000238040000850080013048000000023804000085008001304c00000002100000000500800100410000000250000000050080010041000008005000000005008001004000000800500000000d00800100400003800000000000000000000000000380000080000000000000000000038000008000000000000004000000000000800000000000010400000380000100000000000000000000038000010000000800000000000003800001800000080000000000000380000180000008000000020000038000018000000800000006000003800021800000080000000600000380002180000008000000160000038000218000000800000036000003800029800000080000003600000380003980000008000000360000038000398000000800000036040003800039800000080000003605000380003980000008000000360d000380003980000088000000360d000
  | 83 => 0x2800000000000000000010000000280000000000008000001000000028000000000000800000120000002800000000000080000013000000280000000000009000001300000028000000400000900000130000002800000040000890000013000000280000084000089000001300000028000028400008900000130000002800002840000890000011000200280000284000089000001100030028000028400008d000001100030028000228400008d0000011000300280002a8400008d0000011000300280002a8400008d0000010004300280002a8400048d0000010004300280002a8400048d0080010004300280002a8400048d0080010044300000002a8400048d0080110044300000002a8400048d0880110044300000002a8001048d088011004430000000000000000d0880510040000000006a800104800000000004300000006a800104800000000044300000006a80010480000000004c30000000488001048000000000cc300280001000000000000001000000028000108000000000000100000002800010800004000000010000000280001080000000000001004000028000100000000400000100400002800010000000040080010040000
  | 84 => 0x295422a840000850000003004301295422a84000085000000300c301015422b84000085000000300c301015422b84000085000000300c321015422b04000085000000300c361015c22b04000085000000300c361015c22b04000085000000300c371015c23a04000084000000300c371015c22200000004000000000d37101dc02200000004000000000d37101dc02200800004000000000106100cc02200800004200000000106100cc0000000000420004000010610088000002000042000400001061000000000600004200040000106100000000070000000000000010610000000000080000000000001001000000000700000000000000186100000000070000000000000018710000000000000042000400010000000000000000004200044001000000000000000000420004440100000000004000000000000400010000000000000000004600044001000000000000000000c600044001000000000000000000c620044001000000000000000000c6200444010000000800100000005000010000000000080010000000d000010000000000080010000000d080010000000000080010000000d280010000000000080010040000d2800100000000
  | 85 => 0x2000000006000080000000001041200000100600008000000000104120000010060000c000000000104120000010060000c000000200104120000020060000c000000000104120100020060000c000000000104120100020060000c000000000106120100220060000c0000000001061011002200600004000000000106101100220060000420000000010610110022000000042000000010000000002200800004200000001000028000000000000000000000000002800000000000080000000000000280000000000008000000200000028000200000000800000020000002900020000000080000002000000290002000000008000000300000029000280000000800000030000002940028000000000000003000000294002800000000000000300400029400288000000000000030040002940028800000040000003004000294002a800000040000003004000294002a800000040000003004100294402a800000040000003004100295402a800000040000003004100295402a800000040000003004300295402a800000050000003004300295402a840000050000003004300295402a840000850000003004300295422a840000850000003004300
  | 86 => 0xc400880100400000000000000000c4008c0100400000000000000008c4008c0100400000000000000000000000004104100000000000000000000000418410000000000000000000000041c410000000000000000000000061c410000000000000000000000071c410000000000000000000000071c6100000000020000000000000410000000000000000008000400020400000000000000008800040002040000000000000000880004000304000000000000000088000408030400000000000000008800044802040000000000000000880000c000040000000000000000880000c010040000000000000000884000c0100400000000000000008c4000c0100400000000000000008c4008c0100400200000000400000000000000100120000000040000000000000010412000001004000000000000001041200000100400000000000000106120000010040000000000000010112000001004000040000000001011200000180400000000000000100100000018040000000000000200000000000800000000000400020000000004100400000000000000000020000000060000000000000010012000000006000080000000001001
  | 87 => 0x200000000000400808000804183120000000000040080800080414312000000000004008080008061431200004000000400808000804143120000400000040080800090414312000040000004008088009041431200004000000400808800b041431200006000000400808800b041431600006000000400808800b041431600006000000400808800f041431600006000000400808801f041431600006000000400808803f04143160000600000040080c803f04143160000600000040080c803f14142160000600000040080c803b34140160000600000040080c803b3c140160000680000040000c803b2c100160000600000140000c803b2c100160000600000140001c803b2c100160000600000148001c803b0c100160000600000148001c803b0c900160000600000100001c803b0c920160000600000100000d803b0c920100000600000000100000320c9201000000000000001000010000100120000000000000000000002000092000000000000000000002200009000000000000000000000320000900000000000000080000801004000000000000000088000080100400000000000000008c000080100400000000000000008c000880100400
  | 88 => 0x8004000000004008001004000000800400000000c008001004000000800400000000d0080010040000000000000000000080000000100100000000000000008020000010010000100000000000002000000001000000000000000080100000100100000000000000008030000010010000000000000000c030000010010000000000000000c030000018010000000000000000c03000001c010000000000000000e03000001c012000000000000000000000001021200000000000000000000004102120000000000040000000000010212000000000004000080000001021000000080000400008000000002000000008000040400800000000200000000000000040080010000020000000040000000000001000002000000018000040000000000000000000000000000040080014000020000000000000004408001400002000000000000000440a001400002000000000000000440a101400002000000000000000540a1014000020200000000000000000000800102120000000000000000000080410212000000000004000000008041021200000000000400000000804103120000000000040000800080410312000000000004008080008041031
  | 89 => 0x2000020000000088000002001401200002000000008800000204140120000200000000880000020614012000060000000080000002041001200006000000408000000204100120000600000040800800020410012000060000006080080002041001200006000000408008001204100120800600000040800800120400016080060000004080000012040001208006000000408000003204000120800600000040800000320c000130800600000040800000320c000130800600000040800000322c000120000700000040000000322c000100000700000048000000320c000000000700000048000000320c800020800400000040100000100400012080040000004090000010040001208006000000409000001004000120800600000040900800100400016080060000004090000010040001208006000000409000003004000120800600000040900000300c000120800600000040900000320c000121800600000040900000320c000121800600000040900000330c000121800600400040900000330c000001800600400040900100330c000001800700400040000100330c000001800700000048000100320c000000000700000048000000320c8000
  | 90 => 0x6010000000007f848000000000006110000000007f848000000000006210000000000f808000000000006230000000000f8080000000000022400000000000000000000008000000000000220000020000000800000000040000000002000000010000100000010a000002000000010000100000011a000002000000010000300000011a000002000000010000300000011a001002000000010000300000011a001402000000010000300000019a00140200000001000030000001da00140200000001000130000001da00140200000001000130000001fa00140200000001000130000001fa00148200000001000130000001fe00148200000001000330000001fe00148200000001000330800001fe00148600000001000330000000fe00148000000001000330000002fe00148000000001002330000002fe00108000000001002a300000003e0000800000000000000080000800004000000000010000000000080000400200000000000000000000000100120000000000000800000000010012000000000000088000000001001200000000000008800000200100120000200000000880000020010012000020000000088000002001801
  | 91 => 0x300000000000000000001004100030000000000000000000102410001000000000000000000100000000100000000000008000010000000020000100000000000000102410002000010000000080000010241000200001000000018000001024100020000100000001800000122410002000010000000180000012a410002000010000000180000012b410002000010000000180000016b410002000010000000180000016b410402000010000000188000016b410402000010000000188000017b410402000010000000188000017b410482000010000000188000016f41048200001000000018800001ef41048600001000000018800001ef41048600003000000018800001ef41048400003000000018800003ef41048400003000000018800003efc1048400007000000018800003ef41048020007000000010800003ef41048000007000000010800003ef61048000007000002010800001ef61048000007000002010800001cf690480000070000020108000084b690480000070000020108000084b6d0480000070000060100000084b6d0480000070000060100000044a6d0480000030000060100000040a7d048000002000006010000004087d848
  | 92 => 0x200004000000000000001000100030000400000000000000100010003000050000000000000010001000200000000000001000001000100020000000000000900000100010002000000000000090000012001000200000000000019000001200100020000000000001900000120010402000000000000198000012001040200000000000019800001300104020000000000000980000130010482000000000000098000012401040200000000000009800001a4010406000000000000098000012401040600000000000009800003240104060000000000200980000324010006000000000000098000032401004600000000000009800003060100060000200000000980000306010006000020000000098000030681000600004000000009800001060100062000000000000180000106010002200000000000018080010601000220001000000000008001020100000000000200000000000020000040000000000020400000000000000000000000002040000000000002000000000000000180001004010000000000000000098000100401000000000000000009800210040100000000000000000980021804010000000000000000098802180401000
  | 93 => 0x30000010000011c800000b40d26810000210000011c800000b40d268100802100000118800000b40d268100803100000118800000b40d268008803100000110800000b40d268008800100000110800008800d268008800100004110800008800d268000000000004110000000004106000000000000411000000000610600000000000041100000000071060008800100400000800008800d248008800100400008800008800d248008800100400008840008800d24800880010040000c840008800d24800880010040000c844008800d24800880010040000c844008800d34800880000040000c844048800d34800000000040000ca44048800d348000000000c0000ca44048800d3482000000000000000000010001000200000000000000000001200100020000000000000000000130010002000000000000100000013001000200000000000010000001300100820000000000001000000104010002000000000000000000010401040200000000000000800001040104020000200000000080000104010402000020000000008000018401040600002000000000000001000100020000200000000000000300010002000020000000000000030081000
  | 94 => 0x310000011c804000b40d36800000010000011c804008800d36800000010000011c844008800d36800000010000411c844008800d36800000010040000c844008800d34800000000040000c844048800d348000000000c0000c844048800d348000000000c0000ca44048800d34800000000000411000000000410200000000000041100000000041060000000000004110000000006106000000000000411000000000710603000000000000000000000001000300000000000008000000000100030000000000001800000000010003000000000000180000000001040300000000000018000000000104830000000000001800000020010483000001000000180000002001048300000300000018000000200104830000030000001800000020012483000003000000180000002001348300000300000018000000200136830000030000001c000000200136830000030000001c000000300136830000030000001c000000340136830000010000001c000000b40136830000010000011c000000b40136830000010000013c000000b40136830000010000017c000000b40126830000010000013c000000b40926830000010000011c000000b40d268
  | 95 => 0x10401000d8c4008000006100000010401000d8c401800000610000000040100098cc018000006100000000000000000c2000000061000008000000000000200000000100000000000000000c280000006100000000000000000c280000007100000000000000000e28000000712000000000000000000000001000200000000000008000000000100020000000000000880000000010002000000000000088000002001000200002000000008800000200100020000200000000880000030010002000020000000188000003001000200002000000018800000300104020000200000001880000030010482000020000000188000003401048200002100000018800000340104820000210000001c800000340104820000210000001c800000340106820000230000001c800000340106820000230000001c800000340126820000230000001c800000340136820000210000001c800000b40136820000210000011c800000b40136820000210000011c804000b40136820000210000013c804000b40136820000210000013c804000b40536820000210000015c804000b40536820000210000011c804000b40d36800000210000011d804000b40d368
  | 96 => 0x20000018401000500000000000212000001040100050000000000061000000904010005000000000006100000010000000500001000000610000000000000000080000000061000000000000000008200000006120000010000000000000800000002000001000000080000080000000200000100010008000008000000020000010001000800000800000012000001000100080800080000001200000100010009080008000000120000010401000908000800000002000001840100090800080000000200000104010009080008000004020000010401000d080008000004020000010401000d880008000004020000010401000d8c0008000004000040010401000d8c0008000000000040010401000d8c001800000000004000040100098c80180000000100000000000000080000000000010000000000000808000000000002000001000000010040080000040200000100000009004008000004020000010000000980400800000402000001000000098440080000040200000100000009844008000006020000010000000d844008000006000000010001000d844008000006000000010001000d844008000006100000010001000d8c40080000061
  | 97 => 0x20000080401000d084010000000120000280401000d084010000000120000280401000d084010100000120000280401000d084010100400120000280401000d084010300400120000280001008d084010100400120000280001008d084011100400120000280001048d084011100400020000280001048d084011100420020000280001048d084011104420020000280001048d08c011104420021000280001048508c011104420021000280001048508d011104420020000280001048508c011104c20020000280001048588c011104c20020000280001048508c811004c200200002a0001048508c811004c200001002a0001048508c811004c200000002a00010485088011004c300000006a00010480000000004c300000006a00010480000000804c30000000480001048000000080cc300000000000000005088051004000000000000000000d088051004000020000010000000000000000000002000001000100000000000000000200000100010000000000000000120000010001000008000000000012000001000100010000000000001200000104010001000000000000120000010401000500000000000012000001040100050000000000021
  | 98 => 0x2000028000000480002001100002200002800000048000200110400221000280000004800020011040022100028000000488002001104002210002800000048800a001104002210002800010048800a001104002210002800010048800a001104003210002800010048800a8011040032100028000100488006801104003210002800010048880680110400321000280001004888050011040032100028000100488a050011040032100028000100488a050011060032100028000100488a010019060032100028000100488a010019064032100008000100488a010419064032100008000100484a010419064032100008000100494a010419064032100008040100494a010419064032100000040100494a011419064030100000040100494a011439064030100000040100c94a011439064030100000040100c94a111439064030000000040100c94a0114390e4030000000000100c94a0114020e403200000800000004004000000000020000080000000c004000000000020000080001000c004000000000020000080001000c004000000000120000080001000c084000000000120000080001000d084000000000120000080401000d0840000000001
  | 99 => 0x2000008000100080042001000001200000800010008004201100000120000080001040800420110000012000008000104080042013000001200000800000408084201300000120000080000040908420130000012000008040004080842013000001200000804000488084201300000120000080400048808420130002016000008040004880842013000201600000804000488084201b000201600000804000488084203b000201600000804001408084201b000201600000804000408084201b000203600000804000408884201b000203200000800000408894200100020320000080000000889c200100020320000280000000889c200100020321000080000000089c200100020320000080000000081d200100020320000080000000001da00000020320000080000000001da80000020220000080000000001d680000020220000080000000001b680000020220000080000000001b700000020200000000000000001b500000020400000000000000001b500000022400000000000020000000000002042000008000000400002000000002200000800000048000200000000220000280000004800020000000022000028000000480002001000002
  | 100 => 0x6000000000000080000100000020600000000000008800010000002060000000000000880001010000206000000000100088000101000020600000000010008800010100002160000000001000880001110000216000000000104088000111000021600000000010408800011300002160000000000040888001130000216000000000004098800113000021600000004000409880011300002060000000400048988001130000206000000040004898800113000220600000004000489880011b000220400000004000489880013b000220400000000001409880011100002040000000000040988001110000224000000000004098800110100020400000000000409480011000002040000000000040948201100000200000000000004094820114000020000000000000409482011404002000000000000000948a011404002000000000000000948a011405002000000000000000948a011400082000000000000000948a0100200820000000000000009480110020080000000000000000948011402008002000008000000000042000000000200000800000008004200000000020000080000000800420010000002000008000100080042001000000
  | 101 => 0x200002804010009084010100000120000280401000908401010040012000028040100090840103004001200002804010089084010300400120000280401008908401130040012000028040104890840113004001200002804010489084011300420121000280401048908401130042012100028040104890850113004201210002804010489085011300c201210002804010489885011300c201210002804010489885811300c201610002804010489885811300c201610002804010489885811b00c201610002804010489885813b00c201610002804011089885810300c201610002804010089885810300c203610002804010089885810310c203610002804010089c85810310c203610022804010089c81810310c203610022804010089c81810390c203610022804010089c81c10390c203610022804010089481c90390c203010022804010289481c90390c2030100228040100c9481c90390c0030100228000100c9481c901b0c0030100028000100c94805101b0c0030100028000100c94a05101b0c0030000028000100c94a01101b0e0030000028000100c94a01101b0e4030000000000100c94a0114020e4036000000000000000000100000020
  | 102 => 0x2000008040100010800003000001200000804010081080000100000120000080401008108000110000012000008040104810800011000000200000804010481080001100020020000080401048108000110402002000008040104810880011040200200000804010481888001104020020000080401048188880110402002000028040104818888011040200200002804010481888801004420020000280001048188881100442002004028000104818888110044200201402800010481888811004420020040280001048188801100443002004028000104858880110044300000402a000104858880110044300000406a0001048480000000043004004000000000008000000000000000000000000000480110020080000000000000000848011002008000000000000000084a011002008000000000000000094a01100200800200000800000000004000000000020000080000000800400000000002000008000100080040000000000200000800010008004000000000120000080001000808400000000012000008000100090840000000001200000804010009084000000000120000080401000908401000000012000028040100090840100000001
  | 103 => 0x21000200001000888080030080012100020000100098808003008001210002004010009880800300800121000200401008988080010080012100020040100898808011008001210002004010489880801100800121000200401048988880110080012100020040104898888011048001210002004010489888801104820121000200401048988880910482012100020040104898c880910482012100020040104898c8809004c2012100020040144898c8809004c2012100020040144898c8819004c2012100020000144810c8a11004c2012100020000144810c8891004c2002100020000144810c8491004c2002100020000144810a8411004c200200002000014481088011004e2002000020000104a1088011004c200200002000010481088011004c30020000200080000108801100400002000022008000010880110040000200000200000001088051004000000000000001048000000000cc3002000008000000000000000000000200000800000000000000200000020000080000000000000030000002000008000100000000003000000200000800010000000000300000120000080001000008000030000012000008000100010800003000001
  | 104 => 0x2000010400088019004020000000200001040000000800802000000020000400000000080000000000002000010400000008008420000000200001040200000800842000000020000104820000080084200000002000010482000008008c20000000200001048200000800cc20000000000001048200000010cc2000000000000104a000000000cc2000000000000000000800302008000000000000000008080030200800000000000000000a080030200800000000000000000b080030200800000000000000000b081030200800000000200080000008801100400000000020008000020880110040000000002000800003088011004000000000220080000308801100400000000022008000050880110040000200000000000000000000000000020000000000000800000000000002000000000000080000001000000200002000000008000000100000021000200000000800000010000002100020000000080000003000000210002000000008800000300000021000200000000880080030000002100020000100088008003000000210002000010008880800300000021000200001000888080030000012100020000100088818003000001
  | 105 => 0x401000b880009000000100000000401000b8c0009000000100000000401000b8c0019000000100000000401000b8c0219000000100000000401000b8c0299000000100000000401000b8c0399000000100000000401040b8c0399000000100000000400240b8c0398000000100000000400200b8c0398000000900000000400000b8c0398000000d00000000400000b8c0398000000f00000001400000b8c0398000000f00000003000000b8c0398000000f00000003000000b8c03b8000000f00000003000000b9c03b8000000f00000003004000b9c03b8000000f0000000300c000b9c03b8000000f00000002008000b180bb0000000f000000000000000001b80000000f0000020100000000000080000000000000000010000000009000020000000000001000000000900002010000000000104000000090000201000000000010400000009004020100000000001040000800900402010000000000104000880090040201000000000010401088009004020100000000401040008800900402000000000000104000880190040200000000000010400088019204020000000000001048008801920402000000000000104000880192048200
  | 106 => 0x1000c300e11802200010480000001000c300e118022008104800000010040000e118022008000000000000040000e11806200800000000000000c300000000000410480000000000c300000000000c104800000000000000100001800000000000000000000010000180001000000000000000001800010000100000000000001000000000800000000000000000100080000080000000000000000010008800008000000000000000001000884000800000000000000000100088c000800000000000000000100088c000800000010000000000100098c000800000010000000040100098c000800000010000000040100098c0018000000100000000401000100021800000010000001040000010002100000001000000104000005000210000000100000010400000500021000000210000001800000050002100000021000000180000000008200000002100000000000000000820000000610000000000100000000090000000000000000010008000009000000000000000001000a000009000000000000000001000a080009000000000000000001000b080009000000000000000001000b880009000000000000000001000b8800090000001
  | 107 => 0x118000000a888028000104000000118000000a88802804010400000011a000000a08802800010400000011a000001a08802800010400000011a000000a08802800010480000011a000000a08822800010480000011a000000018822800010480000001a008000018822800010480000001a0080000008a2800010480000001a008200000802800010480000001a008200000802a000104800000008000000000002a0004000000000100080000008a200000248000000100080008008a20000024800000010008000a008a20000024800000010008000a108a20000024800000010008000a10ca20000024800000010008000e10ca20000024800000020008000e10ca20000024800000020008000e10ca20000034800000020088000e10ca200000348000000200c0000e10ca200000348000000200c0000e10ca60000034800000020080000e30ca60000034800000000000000001ca0000003480000001a00c200000802000010480000001a00c200800802000010480000001a00c200a00802000010480000001a00c200a10802000010480000001a00c200e10802000010480000001800c200e10802200010480000001000c300e1080220001048
  | 108 => 0x410ca44048800000000000000010410ca44048800000000000018000000008800800000400000001800000020880080000040000000180000002888008000004000000018000000288800800010400000001800000038880080001040000001180000002888008000104000000118000000288800804010400000011a000000208800800010400000011a000001208800800010400000011a000000208800800010480000011a000000608800800010480000031a000000600000800010480000031a000000600000810010480000031a000000600000010050480000031a0000006000000100d0480000031a0000026000000100d0480000033a0000020000000000d0480000033a0000000000000000d148000003380000000000000000d348000000000000000000000008d34800000000000000000000000cd348000003380800000000000000d348000001180800000000040000d348000000080c00000000040000d3480000001800000000880280000040000000180000008088028000004000000018000000a088028000004000000018000000a888028000004000000018000000a888028000104000000018000000b8880280001040
  | 109 => 0x8013a000000e20004000012480010013a000000e20004000012480010013a080000e200040000124800100122088000e200040000000000100020080000e20006000000000000011a000000000000000092480000011a000000000000000093480000013a000000000000000093480000033800000000000000009348000000000000004200048800000000000000000000c200048800000000000000010000c200048800000000000000010000ca00048800000000000000010400ca00048800000000000000010400ca40048800000000000000010410ca40048800000000000000010410ca44048800000000000010000000008800800000400000001000000080880080000040000000100000008088008000104000000010000001808800800010400000001000000180882080001040000000100000018088208000106000000010000001c088208000106000000010000001c888208000106000000010000401c888208000106000000010000401c8c8208000106000000010000401c8cc008000106000000010000401c84c008800102000000010000411c84c008800102000000010040410c84c008800000000000000040410c84c0488000000
  | 110 => 0xc000040008000000000000000000e000040008000000000000000000e200040008000000000000000000e200042008000000000000000000e210042008000000000000000000e21006200800000000001000000000800080000040000000100000008080008000004000000010000000a080008000004000000010000000e080008000004000000010000000e080008000104000000010000000e880008000104000000010000001e880008000104000000010000001f880008000104000000010000000f880008000104800000110000000e880008000104800000110000000e880008040104800000112000000e080008000104800080112000000e080008000104800080112000000e280008000104800080112040000e200008000104800080112040000e20004800010480008011a040000e200040000104800000012040200e200040000000000000000040200e200042000000000000000000000e200042008000000000000000000e210042008000000000000000000e21006200800000008011a000000020004000012480008011a000000820004000012480008011a000000a20004000012480008011a000000e2000400001248
  | 111 => 0x180000002000008000004000000018000000a000008000004000000018000000a800008000004000000018000000a800008000104000800018000000a800008000104000800118000000a800008000104000800118000000a80000804010400080011a000000800000800010400080011a000000800000800010600080011a000000c00000800010600080011a000000c00004000010600080011a000000420004000010600080011a010000020004000010600080011a030000020004000010600080011a070000020004000010600008011a070000000004000010600008011a0000010000040000104000000408000000000000800000000008011a000000000004000010480008011a000000800004000010480008011a000000c00004000010480008011a000000420004000010480008011a080000020004000010480008011a0c00000200040000104800800000000000000001000000000080000000000080000100000000001000200000004000060000000000100020000000c000060000000000100020000000e000060000000000100020080000e000060000000000100020080000e20006000000000000000000000040000400080000
  | 112 => 0x300000001280000800008400000030000000128000090000840000003000000012800008040080000000302000001280000800008000000030200000128000080000804000003020000012800008000080c000003020000012800008000180c000003020004012000008000180c000003020004012000008100180c000003020004012000000100580c000000000004012000000100d80c000000000004030000000000d80c000004000400000000001000000040000000000000000004000000004000000000000080000400000000000000000000000000008000000100000000000000000000800010010000000000000008000080001001000000000004000000000000100100000010000000000000800000400000001000000080000080000040000000100000008000008000006000000010000000c000008000006000000010000000c000008000106000000010000000c800008000106000000010000400c000008000106000000010000400c000008800106000000010000410c000008800106000000010000411c000008800102000000010040000c000008800000000000000000000c00004880000000000001800000000000080000040
  | 113 => 0x100000000a000008000080000000100000001a000008000080000000100000001a000008000084000000100000001a000009000084000000100000001a000009040084000000100000001a800009040084000000100000001a800009840084040000100000001a800009040084040000500000001a800009040084040000500000001a800009044084040000502000001a000009004084040000502000001a00000b00408404000050200000180100090040840020001020000010010009004084000000102000001000000900c084000000102000201000000800c084000000102000200000000800c084800000102000200000000800c184800000102000200000002800c104800000000008200000002800c10480000000000c200000000000c10480000000000000000000280004000000000000000008000028000400000000000000000a000028000400000000000000000a100028000400000000000000000a900028000400000000000000000a940028000400000000000000000a94082800040000000030000000000000080000800000003000000002000008000080000000300000000280000800008000000030000000128000080000800
  | 114 => 0x280000000000000000000008000028000000000000000000000a000028000000000000100000000a000028000000000000100000001a000028000000000000100000001a000028000004000000100000001a000029000004000000100000001a000029040004000000100000001a800029040004000000100000001a800029840004040000100000001a800029040004040000500000001a800029040004040000500000001a800029044004040000502000001a000029004004040000502000001a00002b00400404000050200000180100290040040020001020000010010029004004000000102000001000002900c004000000102000201000002800c004000000102000200000002800c004800000102000200000002800c104800000000008200000002800c10480000000000c200000000000c1048000000000000000000018000000000000000000001000001800000000000000000000000000180000040000000000000000000019000004000000000000000000001804000000000000000000000000180401000000000000000000800010040100000000100000000000000800008000000010000000080000080000800
  | 115 => 0x2000010080080010004c300000002000010480080010004c300000002000010480088010004c30000000200080000008801000400000000001000000000000100040000000000000010000000000004004000000100000800000000000080000000010000100000000000000000000001800010000000000000000000000100000800000000000090000000018000080000000000009000000001800008040000000000900000000180000804000000020090000000038000080400000002009000000003800000050000000200900000000380000005000000020090080000038000000200000002009008000003800000020000000200d008000003800000000000000300d0080000000000000000000080000000000000000000002000008000000000000000000000280000800000000000000000000128000080000000000000000000002800008000004000000000000000280000900000400000000000000028000080400000000000020000000000008000000000000002000000000000800000040000010200000000000080000004000001020008000000008000000400000302000800000000000000040000000000080000000000008004
  | 116 => 0x800008002000000100c000000000800008042000000100c000000000800008042000010100c000000000004008042000010100c000000000004018042000010100c000000000004008042000010100c0010000000040080c2000010100c001000000004008082000010300c001000000004008083000010300c001000000004008083001010300c001000000004008083001810300c0010000000040080a3001810300c0010000000040080a3801810300c001000000004008083801810300c101000000000008001000210000c101000000000400001000210000000100000000000000100021000000410000001000000010002100000041000000100000001000210000006100000010000000500021000000610000000000000000082000000061000000000008000000000004c100000000800008000000000004c100000000800008040000000004c100000000800000040000010004c100000000004000040000010004c100000000000010040000010004c100000000000010040000010004c1010000000000100c0000010004c1000000000000100c0080010004c1000000000000100c0080010204c1000000020000100c0080010004c100
  | 117 => 0x12002100000001840004e000000030002100000001840004a0000000300030000000018400048000000002000000000001000002000000000000000000001000008000000000020000000000100000800000000000000000000010020080000000000000000100001002008000000000000000010800100200800000000000000001480010020080000000000000800000000000080000000008000080000000000008000000000800008040000000000800000000080000804000000020080000000008000080400000102008000000000004008040000010200800000000000400804008001020080000000020040080400000100008000000002000018040000000000800000000200001804000000000080010000020000180c000000000080010000000000180c0000000000c0010000000100180c0000000000c0010000000100180c0000000000e0010000000000180c0000000000e00300000200004000000000000000000000028000400000000000000000000000000028000000000000c00000000001002000000000000040000000000000200000000000004002000000000008000000000100c000000000800008000000000100c000
  | 118 => 0x2012000003000001000c800000003012000003000001000c000000003012000003000001000d000000003012000003000001000d001008003012000003000001000c001008003016000003000001000c001008003016000403000001000c001008003016000403008001000c001008003016000003008001004c001008007016000003008001004c001400007016000002000001004c001000007016000000000003004c00100000701600000000000300cc00100000700200000000000320c800000000700000004000000320c8000000000034000000000000000c001000000034000000000000000c003000000034000000000000000e003000000034000000000000000e403000000034000000000000000ec03000001034000000000000000ec03000000034000000000000000fc03000000034000000000000000fc070000000120000100000010000000000000012000210000001000000000000001200021000000100000020000000120002100000010000042000000012000210000001000004a000000012000210000001000004e000000012000300000001000004e000000012000300000001040004e000000012000300000001840004e
  | 119 => 0x1000200000000e000002008000001000600000000e000002008000001000600000000e010002008000000000013000000000000000082480000001300000000000000008a480000011300000000000000008248000001130000000000000000924800000001000000000000080002480000002100000000000008000248000000016000000000000000c000000000816000000000000000c000000002016000000000000000c000000002016000001000000000c000000000036000000000000000c00000000000600001000000000000000000020100000010000002008000000002010000003000000200800000000201000000300000020088000000030100000030000002008000000003010000003000000200900000000301400000300000020090000000030140000010010002009000000003000000081001000200900000000300000000100100020090010080030000000010010002008000008003000000003001000200800000800300000000b0010002008000000000012000000000001000c000000000812000000000001000c000000000812000002000001000c000000000812000003000001000c000000002012000003000001000c000
  | 120 => 0x400005000000000000000004004040000580000000000000000400404000058000000000000000041040400005800000000000000006104040000580000000000000100610400000058000000000000018061040000000012000000000000000c000000000812000000000000000c000000002012000000000000000c000000002012000000000000000c800000003012000000000000000c000000002012000000000000000d000000002012000001000000000d000000002112000001000000000d000000002112000005000000000d000000002132000005000000000d000000002130000005000000040d000000002130000005800000040d000000002130000015800000040d000000002130000014000200040d000000002130000014000200000d008000002130000004000200000d048000002120002004000200000d008000002000000004000202000d008000000000000000100200000d008000000000000000180200000d0080000000000000001c0200000d0080000000000000001c1200000d0080080000000000001000000008000010002000000004000002000000001000200000000c000002000000001000200000000e0000020000000
  | 121 => 0x400007000000000000002008c002400007000000000000003008c00240000700000000000000300cc00200000700000040000000300cc00200000700000000000000300c8200000000000002400000000000c002000000000002400000000000c003000000000002400000000000e003000000000002400000000000e403000000000002400000000000ec03000001000002400000000000ec03000000000002400000000000fc03000000000002000000000000fc0b000002000000000080002020a002000002000000000080002028a002000006000000000080002028a002000006000000000080002028a802000007000000000080002028a802000007000000000080002028b802000007000000010080002028a802000007000000011080002028a802000007000000011080002028a842000007000000011080002028a84a000007000000001080002028a844000007000000001480002028a844000007000000000080102008a844000007000002000080102008a8440000070000020000a0102008a8440000070000000000a0102004a8440000020000000040a0102000a8040000000000000001a0100000a8040000000000000001a1100000a804
  | 122 => 0xb000000000000006492000000000000000000000008c240000000000000000000000008ca40000001000000000000000008c240000000000000000000000008d24000000000000000000000000cd24000000000000000000000000ed24000000000000001000000000ed24000000000000000000000000ed248000000000000404000000000100000000000000040c000000000100000000000000040c008000000100000000000000040c008000000100100000000000040c008000004100100800000000040c008000004000102800000000040c00800000400010080040000004040080000040001000000100000404000000000000100000010000040400000000000210000000000004040000008000021000000010000000000002000c000000000810000000000002000c000000000810000000000002020c000000000810000000000002020c002000000810000000000002020e002000002000000000000002020e002000002000000000000002020e802000003000000000000002020e002000003000000000000002028e002000007000000000000002028e002008007000000000000002008c002010007000000000000002008c002
  | 123 => 0x30000000038010003009000000003004000001001000300900000000000400000008000030010000000000000000800800000001000000000000d000000000000008224000000000d0000000000000082a4000000000d000000000000008aa4000000010000000000000000c000000000810000000000000000c000000000810000002000000000c000000000810000002000000000c800000001810000002000000000c000000000810000002000000000d000000000810000002000000000d002000002010000002000000000d002000002200000002000000000d002000002200000004000000000d002000002200000000000000000c042000000200000000000000008c040000000200002000000000000000000000022000200000000000000000000022008000000000000004002000002200800002000000000400200000220080000a000000000400200000220080000c000000000400200000220080000c000000000600200000220080000c000000000640200000000080000c000040000640200000000080000420004000064020000000009000000000000006402000000000b000000000000006402000000000b000000000000006482
  | 124 => 0x68000000000000029084100000000200000000000000000c000000000a00000000000000000c000000000a00000002000000000c000000000a0000000a000000000c000000000a2000000a000000000c000000000a2000000a000000000c004000000a2000000a000000100c00400000222000000a000000000c00400000222000000a000000000c80400000322000000a000000000c00400000322000000a000000000d00400000322000000c000000000d00400000322000000c000000000d20400000322000000c000000000c24400000322080000c000000000820400000122080000c00004000082040000012208000042000400008204000001220900000000040000820400000110090000000004000082040000011009000000000400008224000000000000000000000200c000000000800000000000000200c000000000800000002000000200c000000000800000002000000300c000000000800000002000800300c000000000800000002800000300c00000000200000000280000030080000000020000000028000003008800000003000000002800000300800000000300000000280000030090000000030000000038000003009000
  | 125 => 0xc0000000020000100d0000000000e0000000000000100d0000000000e0000000000000100f0000000000e0000000000000180f00000000000000000002000020000000000000000000000200802000040000000000000000000080000004000000000000200000008000000000000000000004000200002000000000000000008400020000200000000000000000a400020000200000000000000000a400020080200000000000000000a400024080200000000000000000a500024080200000000000000000a50042408020000000000000000400000000000000000000000000080000000000000000000000000000000000000080000000000000000000000000008800000001000000000000000000800000000000000000000000000090000000000000400000000000009000000000000000000000000000c000000000800000000000000000c000000000800000002000000000c000000000800000002000000100c000000000800000020000000100c000000002800000020000000100c000000002800000000000000100c100000002800000000000002100410000000280000000000000290041000000028000000000000029084100
  | 126 => 0x8000c000200000000010000000008000c000200000000010080000008000c000200002000010080000000100c000200002000010080000000100c001200002000010080000000100c000200002000010480000000100800020000200000248000000210080002000020000024800000021008000200002000003480000002100800040000200000348000000210880004000020000034800000028088000400002000003480000002800800040000600000348000000300080004000060000034800000010008000001002000003480000001000800000180200000348000000100080000008820000024800000000004200000000000010000000000008020000000000000000000000000042000000000008100000000000004200000000000810080000000000c200000000000810080000000000c201000000000810080000000000c200000000000810480000000000c3000000000008104800000000040000000000000800000000000000000000000400080000000004000400000000000000000000000000004000000000000010010000000000c000000000000010010000000000c000000000000010090000000000c0000000000000100d
  | 127 => 0x2000009000000000f000000000002000019000000000f000000000000000001800000000f000000000000000001a00000000f000000000000000001a80000000f000000000000000001b80000000f00000000004000000000000000400000000000400000000000000044000000000040002000000000004400000000004200200000000000440000000000420020000000080044000000000043002000000000004400000000004300200000200000440000000000530020000020000044000000000043002000002000004500000000000300200000200000470000001000030020000020000047000000100000002000002000008000000000004000000000000002000000000000400000000000000204000000000040000000000000020c000000000050000000000000020c000000000040000000000000020d000000000000000000000000020f000000000000000000000000022f00000000000000000000000002ab00000000000000000000000002eb00000000000000000000000003e300000000000000000000000003eb000000000040000000000000100000000080004000000000000010000000008000400020000000001000
  | 128 => 0x20000000000002000000000000002000000000400200000080000000200000000040020000008000000020000000004006000000800080002000000000400600000081008000000000000040060000008100800000000000006004000002000080000000000000200400000200000000000000000008000000030000000000000000000000000003000080000000000000000000000000004000000000000000000000008000400000000000000000000000800040008000000000000000000080004000a00000000000000000008000c000a00000000000000000008000c000a00000000000040000008000c000a000000000000c0000008000c000a000020000000c0000008000c000a000020000000e0000008000c000a100020000000e0000008100c000a100020000000e0000008100d000a100020000000e0000008100d000a180020000000e0000008100d000a180020000000f0000008100c000a180030000000f0000008100c000b180030000000f0000000140c000b180030000000f0000000200c000b180030000000f000000000040000001000000000f000000000042000001000000000f000000000002400001000000000f
  | 129 => 0x200000000000000000000000001020000000000000000800000000102000000000000020000000000000000000000000002000000000001000000000000020200000000000100000000000001000000000000000000000000000000000000000002000000000000000000000000000201000000000000000000000000020100400000000001000000000000000000000000000000000000000000000002
  | _ => 0

def stepWords : ℕ → ℕ
  | 0 => 0x1601da00f6030143013e08016801641901f502800f019f027f0e0196027e1801ed027c06015e0159030144027b0c0188027a1601dc00f61301c002781d021e02772b026f02761201b502751c021302742802730272090171016c09016e02710f019d02701901f3011f1d021e026e1301c0026d1201b7026c1c0215026b280267026a09017002690f019d02681901f3011f09017202660f019f02651901f5011f
  | 1 => 0x1b020a02a30802a2011c25029e02a10c018602a003029f01a206002501c103029d013d060025015a25029b029503029a013f2a029902970802980166060025015c0802960165060025015a030141013c0f019f02931901f50292270291028b0e019602901801ed028f250281028e030142028d0c0186028c1601da00f61901f5028a0f019f02890e019402881801eb0287250283028603014002850c01860284
  | 2 => 0x1c021302c30902c201c527029c02c12a028202c00e019202bf1801eb02be1101ab02bd1b020a02bc0802bb011c25029e02ba0c018402b91601da02b80302b701fa060025011822024b02b521024302b420023b02b32c027902b21f023302b128029402b02b02af02ae09016f016a0f019d02ad1d021c02ac1301be02ab1201b502aa0902a901c527029c02a82a028202a70e019402a61801eb02a51101ac02a4
  | 3 => 0x2b02af02e31101ab02e21b020a02e11201b302e01c021302df0802de011c0602dd0057090025011f0f019e019921024302da22024b02d920023b02d82e02b602d71f023102d62802d502cb2702d402d30e019501901901f502d20f019f02d10e019202d01801eb02cf25028302ce03014002cd0c018402cc1601da00f62c027902ca1d021c02c91301be02c82b02af02c70f019d02c61901f302c51201b502c4
  | 4 => 0x90303011f1f023103022702d403010e019203001801eb02ff2a028202fe1101ab02fd1b020a02fc0802fb011c25029e02fa1601da02f90302f801fa0c02ed02532b02f102f62802dc02f51901f302f40f019b02f31301c002f21d021e02f01201b601b11201b302ef1c021302ee09016e011f2702d402ec1801eb02eb0e019202ea2802dc02e91901f302e80f019b02e71301be02e61d021c02e52a028202e4
  | 5 => 0x1901f303232b02f103221201b303211c021303202c02f7031f1301be031e1d021c031d09031c011f2e031b031127029c031a1f023303190e019403181801eb03172a028203161101ac03151b020a0314080313011c25029e03120c0185018122024b0310210243030f2f02db030e200239030d2b02f1030c1201b3030b1c0213030a2802dc03091901f303082c02f703071301be03060f019b03051d021c0304
  | 6 => 0x129034301013103421401ca00950d018d018a1901f5033f1801ed033e1701e5033c0501550150030144033b1601dc033a02013b03391501d3033704014c014700012b033601013203351401cb0095270333032b0e0332019125033103120c03300183200239032f210241032e1901f3032d0f032c025a030047013f0e0193018e22024b032921024303282f02db032720023903262802dc03250f019b0324
  | 7 => 0x26034c036302013a01351401ca036103014403601901f5035f1801ed035e1601dc035d1501d1035c000127035b260357035a1701e40359020137035801012f009503014403561801ed03551701e5035402013903520a017b0178000127035101013103501401ca009526034e034124034c034d0b0180017c1701e5034b030144034a1901f503491801ed03481601dc03471501d30346230340034502013b0344
  | 8 => 0x1a02010383040382022024037e03811501d1038000037f01de050010022200012801232a027d037c24037b037500037a01262903790377040378014a0500100153040376014805001001512a027d03741c0213037329033d03721501d1037100037001241a0201036f04036e01480500100222240364036c23036b036500012a01252503690312270368032b28036703342d034f036623035303652403640362
  | 9 => 0xe03a3025603004701fa1c021303a12c027303a0270391039f2a0282039e250283039d1b020a039c1601da039b06039a022523037d039929033803981401ca039724037e03961a020103951501d10394040393022000039201de05001002222c0273039009038f016b1c0213038e25036d038d030142038c1601da038b2a027d038a1b020a03890803880165060387017523037d038629033803851401ca0384
  | 10 => 0xc018403c311005601182a015f015d27036d02830f019c019730032a03be21024103bd20023903bc2b02f103bb2e036a03ba2803a203b91901f303b80f03b7025a2503b603ad0c03b501822703b403b20e03b3018f030047013f1f023103b121024103b01801eb03af0303ae013d0e0047025621024103ac20023903ab1901f303aa0f03a9025a1f023103a827029503a71601da03a61801eb03a50c03a40253
  | 11 => 0x1b00a703e30f03e2019a2703e1032b1801ed03e003014203df2c03de03db1d021e03dd09017203dc08002000cc21024103da22024903d91d021c03d80903d7016d130070026222024b03d530032a03d42f03d303bf20023b03d22803d103c02b03d003a22503c103cf1201b703ce1c021503cd1601da03cc0603c203cb1b00a703ca2e03c903c61f023303c80c018603c711005601181b00a703c51f023103c4
  | 12 => 0x1501d104031401ca04021801eb04011901f304001701e403ff0203fe01f801000701f73103d603fc22024903fb1600d903fa1b00a703f91203f803c72b03f703a22503c103f62f03f403f52e031202531901f503f30303eb03f20903f103ed2c017203f02e03e703ef3003e803ee0f03db019a2c03ec016d1d021e03ea27014201401b00a703e918008d03dc21024302d51901f503e63003e503e42102430294
  | 13 => 0x4014f00af1901f3042227029504211801eb042003041f01fa23041e040e24041d041700041c012626041b041901041a012e02000701360204180134010007012d27029504161901f304151501d10414000413012426040f04121701e40411010410012d02000701f80201380133270295040d1901f3040c1801eb040b03040a01fa1401ca040924037e04081501d1040700040601de2604050404010130012c
  | 14 => 0x29044004431a02010442050154044104014b00af1b00a7043f1a0203043e04014d043d05015600af2b043b04292a043a015b1b00a704391501d3043823043004371401ca0436000129043529043404311a0203043304014d043205015800af05015701522b042f04292a042e015b1401cb042d29042b042c04014e01492b042a04291a020304282a015c015a00012b04271b00a704262a0425015b0501580424
  | 15 => 0x1c0450046320045204620c0461044f2f045504603103d6045f1601da045e28045d04231901f5045c2b045b03a20303eb045a3002dc045912045801b009045703ed0f045601982c017203db2e04530454250187018425018801862f023b02392e023302312b021502131600d9044e1b00a7044d2803fd044c25044b04232b044a04292a0449015b24043c04481501d1044723036b04461401ca04450001270444
  | 16 => 0x1e022a04830b0482017d10005502511201b401af1c0450047f1a0201047e1501d1047d05047c0222220249047b200452047a120479025e2d034d04781e022a04770b0476024e10005502512a016101601c0450047325047204651601dc04712b0470042924043c046f1b00a7046e2a046d015b1501d1046c23036b046b1401ca046a000127046929044004681a02010467050154046604014b00af1f04510464
  | 17 => 0x14007804a304000900af0a0031002f1a020201fe3103d6049f06049e04742b049d049c25047503c2220249049b200452049a1c045004992f04810498120497025e290496048f240495033d05049401532d049104930b0492017d10005501a610049001a70b0055017e1c0450048e220249048d200452048c2f0481048b12048a025e240489048005048801512d048704861001a901a51a020104852202490484
  | 18 => 0x3204a004c32904a104c224043104c105015404c01501d004bf06049d04be1a020004bd1f045104bc20045204bb1c045004ba1601da04b91b00a704b80004b704a50c04a704b61204b503c72f04b403f52803f404b31901f304b227029504b12c04b002af09017004af26040f04ae1801eb04ad1d021e04ac07016304ab1701e304aa0304a901fa0204a800cb01000700050b04a204a60a0030002e1b00a704a4
  | 19 => 0x1600d904e30604e204df0504e104e0040010000e04000f000c1c045004de25042904dd1b00a704dc2a027d02253204a004da2904a104d91a020004d81f045104d720045204d61c045004d506049d04d424043104d31501d004d205015404d12504c804d01601da04cf3104ce04c51b00a704cd0004cc04a522024b04cb2f04ca02f10c04a704c91201b703c723036b04c71601dc04c600012704a522024904c4
  | 20 => 0xc050304f81204f9050231050104fc30032a050021024104ff0f04fe025a2e033404fd2503b503ad20045204fb1c045004fa220249025e11005d005c2504f703f52e018301822b04db04f53104f4048130032a03c01504ed04f21901f504f12c027304f00304ef04ec0904ee016b08002500242401d201d018008d04eb2401ce04ea14007804e90204e604e817008504e7010001009526013901370c04a704e4
  | 21 => 0x2004520523210241025a1901f305211c045005201d021c02281901f3051e1c0450051d1d00bc051c2c016702282b049d051a23037d01c632051804ed2401d301d10205150516170085051401000200001400780513010001009508002200210e004700462b04db050f16050d050e06050c04df2501dc01da200452050b1f0451050a2b04db05090004e505083204a005072804f305061901f305052f04f60504
  | 22 => 0x1801ea054303054205170904ee05412c054005220c0537053f12053b053e31053d04fc30053a053c1301bf01ba11005b00592102430539200452053822024b02f72b049d05361204f9053531053404fc22024b05330004e2053233051005312501d60530150519052f200452052e1901f3052d270295052c1801ea052b03052a05170904ee05290f051105282c05270522300526052521024302f71901f30524
  | 23 => 0x300563053c210243027933051005612501d60560150519055f200452055e2b049d055d0004e2055c140078055b32051b055a2804f305591901f3055827029505571801ea055603055505170904ee05542c055305222f0552054e310551048130055003c022024b054f21024302792b049d054d0004e2054c330510054b2501d6054a1505190549140078054832051b05472804f305461901f305452702950544
  | 24 => 0x32058305822301c901c615051905811c045005802904a1057f2401ce057e1a0200057d05015404a5330510057b1c0450057a06056205791b00a705782a020605772501d60576200452057522024b05742c056705732b02af05721b00a705712f056b05702e0312056f1201b3056e1f022f056d1101ab056c0c005703c71b00a7056a0c045505691201b505681f00d803c722024b056620045205652f0564053d
  | 25 => 0x2904a105a31a020005a22c05a1059d0305a00591000588059f05059e04a504000b00082f0481059c220249059b1c0450059a2004520599120598025e1d021c05970905960522300592059521024105940f0593052513007002621301bd01b81d021e059009016e03ea1901f3058e1c0450058d2c058c02af090170058b1d021e058a03058903ea00058805860204a80587010006000315051905851400780584
  | 26 => 0x2805c305ac2c027305c20905c1016b1d021c05c020045205bf1901f505be33051005bd2501d605bc0303eb05bb18008d05ba15051905b90005b805170c04a705b71f00d805b61c045005b506056205b41b00a705b322024905b22f048105b130059205b01205af03c721024105ae0f05ad0198130070026206056205ab15051905aa33051005a91c045005a81901f305a731057c05a62b058f05a532049c05a4
  | 27 => 0x303eb05e318008d05e20005e105170c04a705e01f00d805df2b05de05cd0905dd03ed2c017205dc1d00c405db3105d405da22024905d930059205d81205d703c721024105d61305d502620f03db006e20045205d31f00d805d21c045005d11b00a705d022024b05cf2f05ce02f11201b703c733051005cc1c045005cb06056205ca1b00a705c92a020605c82501d605c720045205c63105c505c422024b0572
  | 28 => 0x2f048106030c060204f70f0511060106060004291204f905ff0904ee05fe30059205fd0805fc01761305fb01c40e006801a42701ec01ea1204f905f80905f305f70f006b05f60305f505120e05f400f908006800cf0f006f006c1901f401f01c0214020f33051005ef1605ee05ed2501db01d815051905ec33051005eb20045205ea1c045005e92501d605e806056205e71b00a705e62805e505ac1901f505e4
  | 29 => 0x2b05f106231c021106220606210429310620061722024b061f110619061e12061d061c2f01b501b31f00ff061b200106061a0c011b00d92e01ac01ab2a020b020806061604292f048106150c061404f71204f906131805fa0612030611008e2701e806102a0206060f2c060b060e300592060d2e032b060c11060401c22a0206060a1805fa0609030608008e0904ee06072701e806061d021e060508016700cf
  | 30 => 0x1c021106431805fa06421b06180641250629064006063f00a82c060b063e1d021c063d310631063c220249063b2f0481063a300592063920023706382e03120637210241063613063502621f022f06340c063300d91204f906321105f9061a2b05f106301c0211062f1b0618062e06062d00a82a0206062c22024b062b110619062a12061d061c1b061806282a020606273405f006262805f206251901f20624
  | 31 => 0x33066306481f045106623405f006612b05f1066025065f01d906065e04292f0481065d0c065c04f71204f9065b1c0211065a22024906592002370658110657061a18064906562805f206551901f2065421024106532c065206501d021e06511305f901b903064f008e0f0511064e1204f9064d2f0481064c0904ee064b1d021c064a1305f901c42701ed01eb3405f006472805f206461901f206452b05f10644
  | 32 => 0x25068301d906068204291b067a0681310680067922024b067f12061d067e200106067d11067c061a2a067b06192e01ae01ad2a020c020a3405f006782b05f10677330676064825067501d906067404292f048106730c067204f71204f906712002370670220249066f180649066e1f0451066d2805f2066c1901f2066b1c0211066a110669061a300668066421024306672c0666059213066501bb1d021e05f9
  | 33 => 0x1f00d806a31306a202621206a103c70f0070006e3405f0069f160689069e00069d06930604e2069c33068a069b1b0618069a2a020606992501d506982b05f106971c0211069622024b069512061d0694200106057233068a06922501d5069115068c0690140078068f320583068e2301c7068d2401cd01dd14007a00770f006a011f2501d701d43405f006882b05f106871c0211068633068506481f04510684
  | 34 => 0x1906bd06c30306c203ea00058806c105059e06c015068c06bf1a009e059f2c021d021a1d00c200c12801ef06bb18008d06ba27029501f93405f006b82b05f106b71c021106b62805f206b51901f206b416068906b333068a06b20006b106931b061806b00c04a706af03058806ae0604e206ad2c059106ac1d021c06ab0906aa03ea3106a006a922024906a82f048106a730059206a620023706a521024106a4
  | 35 => 0x2a027d06e31b00a706e20906e106c91306a106e00806df06db0106d706de1800ce06dd1406dc06d4170080007f30059206da0e06d806d911006301c311006500640406d606d50700180017070016001532058306d32301c706d226040506d117007e01f60500a3009e34045006ce2b05f1021105059e06cc1606c606cb15068c06ca1a009e059f1c06c506c70c04f9053b1606c606c41b00aa00a81900c300c0
  | 36 => 0x1b00a707031d06be070209070106c91306a107000f06ff006d2c021806fe31061d06fd25042906fc2f048106fb30059206fa2a027d06f92e031206f82706f106f70806f606db3406f506ee0106d706f43304dc06f31806f206dd1900ce008d2e031206f02806ef02950e01a3018f0606c806ed1606c606ec25042906eb0006ea06cd03058806e933068a06e81906e706bc31061d06e62f048106e52e031206e4
  | 37 => 0x1606c6072300072206cd1b00a707210c04a70720030588071f2b071e070a34071d05f128071c02af3105d4071b19071a01f1270719071618071807170800ce00b93301e901e7300592071500071406cd03058807131606c607121b00a7071109071006c92a0282070f2e032b070e08070d06db0106d7070c1800ce070b3301e606dd0606c807091c06cf070800070706cd03058807060c04a707051606c60704
  | 38 => 0x220249074321010e0742200106074106074007312b049d073f0004e2073e2f0481073d34025e073c16073b0693190738073a090739068b0304ee008f200106073721010e073609073506bd0f012200ef33045107332e0232022f1f00db00d920010607301606c6072f00072e06cd1b00a7072d0c04a7072c1f00d803c71c06cf072a3506b907291d06be07282c021807270606c8072609072506c91306a10724
  | 39 => 0x1c06cf07633506b907621d06be07611f0734076013075e075531024b0249210112075d0e075b00e633067a06180905f3075a1906bd0759160758074906075706c9110756061c08006800b912072b07541c06cf07533506b907521d06be07511f0734075031074f074811067c074e22024b074d1b0100074c06074b0731190738074a16061c0749030091008d12072b07471c06cf07463506b907451d06be0744
  | 40 => 0x1d06be07832c021807821c06cf078112072b07801b075c077f22075f077e06077d07312b049d077c0004e2077b180767077a27071707792a028207783301e607772e022d077601077506dd0806d7077431076c077313077206db2f048107710905f307703404fc076f1906bd076e03076d05121600cf069311067c076b130768076a21010e07690e06d8011c3001be01bc22075f07661b075c076512072b0764
  | 41 => 0x1a07a3009a07001107a205002800a11a009d009c360786079f1f0734079e2c0217079d310768079c220247079b1b079a0796110799010008079707981800bb00b80e078d006636078607952c021707943107680793220247079221011207911f0734079018078f078c08078e00b90e078d00e611006800672c0217078b270717078a2a028207893301e6078808078702260106d706dd1f073407853506b90784
  | 42 => 0xd003900382a016601651407c007c11700820081170084008328016d02af34045207b60606c807bc1f073407bb22010407ba34051907b90007b8068c0c04a707b72007b6011a2f023a02371500a600a41207b307b10606c807b21606c600a70407a907b01a07af009a1507ae06d00507ad00a107001107ac0905f307ab0607aa07310207a8001a07001400121607a700ab0004e207a61507a500790307a40512
  | 43 => 0x7001107e30c07e207320004a707e105059e07e00307df07dd19009407de0f0511012102051500261f073407db22010407da2007be07d91207d801070606c807d70407a907d607001107d51907d407491507bd07d30c07d2011a03009207d102008807d00004a707cf05001a002627071707cd3301e606dd22010407cb1800e6011e22010407c91807c207c80e07c6011e300242023f0a07c407c50d00370036
  | 44 => 0x5002800540606c808020906a108011c07ff08001606c600a71f073407fe0107ca07fd22010407fc2007be07fb1607e807dc0606c807f91c07f707f81606c600a70906a107f60606c807f51f073407f40107ca07f30407a907f207001107f122010407f02007be07ef1607e807ee0507b507ed1907ec07490c07eb011a03009207ea0004a707dd1e00e300e21207e701070906a107e60606c807e50407a907e4
  | 45 => 0x1e00d0082305081d082210081e08211a00fc08200b0053081f15009f01160b005400520004e2081c03081b05120407a9081a0700110819020028001a0407a90817100810004e1f073408150107ca08140407a9081307001108121a07fa08111700b408030d080f00340407a9080e070011080d1c0107080c0905f3080b0f006b080a060809073103080805120c080700440004e208060b0805002c020804003d
  | 46 => 0x2b08430842340210020e2a0205084134020d084025042902242007be083e360786083d1c0107083c06083b073116061c083a2b049d08390004e2083834020d06931d083607a02107c7083522011408341f0734083311083201001d083107a02107c708302007be082f1f0734082e220104082d0107ca082c0e082b07cc18082a07ce12081608291c010708280905f3082706082607311407b408250a08180824
  | 47 => 0x606c808631600a90862000860086103009000011a085f085404085e085502085d085b150857085c17008a0088030588085a070019002915085808491a07b500a517008c008b2401cf01cc14009b009803058808532a020508521500a0085107084608501700b4084f020088084e040029084d140099084c320583084b2301c7084a2901fd021f1a07b500a20d004100400d006200611700b700b604004f004c
  | 48 => 0xe078d08831800e607ce1d088107a02107c70880220114087f2007be087e1f0734087d1b0837087c1800ba087b270717087a01087907ce3301e608780e07c6087719086d08761608750872030874008e0c087307320f051100f934086e08712501d5087000086f069303058806bc2801f101ee1c086c086b050859086a0900c706bd02085d08691800ba08682007be0867360786086612086501070900c80864
  | 49 => 0x8a308a10c04a708a216073200f803002308a005059e089f04000900271a0896089d32089c089b2901ff01fc1a0896089a1700b308992c021708982901fd08972601e002231700b500b20600ad00a91608930749030890008f31024a0247220110010f34086e088f2801ef088e2c0217088d2b02af088c1c0889088b06088a06c60904ee02270900c506c52107c708871f0734088608088508820106d70884
  | 50 => 0x36078608c32107c708c213088808c11d089108c01808bd08bf1b08be078c0800bd07982107c708bc13088808bb1d089108ba36078608b922089208b82007be08b71908b608940608b508b31206c808b41c0107073836078608b22107c708b113088808b01d089108af1908ae089402085d08ad2007be08ac0f08ab00ef1f073408aa0e08a900e60808a806d80107c208a70708a6089e0908a506c903002308a4
  | 51 => 0x1a00c908e30608d608e21c08e108d705085908e01500a008df2007be08de1208dd01070906a108dc0c08db073200007b08da0308d907dd19009308d80f051101211606c600a736078608d532089c08d42901fd08d33508d208c41d08d108c522089208d01308cf08c62007be08ce2b049d08cd1206c808cc1c010708cb0905f308ca34020d08c905081d08c824015108c715009f022121011108912c02190216
  | 52 => 0x11090301000800be09020107ca09010407a909001406dc08ff07001108fe17007e08fd1a00c908fc0608d608fb1c08fa08d71208f9010705085908f80906a108f71608f108f60c08f5011a0004a708f40308f307dd19009008f20f051101213508f008c436078608ef1d08ee08c50800be08ed1f073408ec22089208eb1308ea08c61108e901000107ca08e81406dc08e70407a908e607001108e517007e08e4
  | 53 => 0x220892092313092208c62007be09211209200107050859091f0906a1091e0f091d012100091c000902091b085b0b0848091a0d003f003e33091309181a08550917140099091233091309150407a909141406dc09122a020702041a0855091132089c09102901fd090f2a0205090e2301c7021f0c0511090c0e0045004335090a08c436078609091d090808c5220892090713090608c62007be09051f07340904
  | 54 => 0x13094308c62007be09421f073409411b090b09400800bc093f330913093e01093d09160e07c6093c19086d093b06093a09302b049d09390004e209381206c809371c010709360905f30935110934083f34020d093303093205120c0931005a1608730693360786092f04092e091935092d08c41d092c08c5220892092b330913092a19086d09291c092709281606c6084435092608c436078609251d092408c5
  | 55 => 0x106d709631406dc096217007e0961070960001305095f000a02095e001b150096095d320856095c2904a1095b2601e101630c00dc00d8210958094f1309510957220956010e18094a09550e06d80954110063011d37094d09522e022e022b22011301122c021e021c37094d094e30023e023c35094c08c4210949094b18094a094833064905fa300243024135094708c436078609461d094508c52208920944
  | 56 => 0x1a085509830c098207322f0455098103098005120004e2097f18094a097e0106d7097d1406dc097c17007e097b31097a02480e00eb09792e097802303009770240150096097632085609752401cd09742904a109732601e109722301c809712d034d0970070163096f1001a8096e0d018c096d0a0179096c1e0117096b0b004a024d2b049d0969280273096809016e096703096605120004e2096518094a0964
  | 57 => 0x9016e09a30f006a09a220012009a11609a0095a34050d099f04096a099e1a0855099d020996099c150086099b320856099a2904a109992601e10998070163099705001a00cb37094d099536099409131f099309531d095009920809910959210990094f130951098f22098e010e1c06cf098d1206c8098c2b049d098b280273098a09016e09890f006a09882001200987160986095a34050d098504096a0984
  | 58 => 0x2805f201f22801f501f31f09c109533609c009131d095009bf0809be09591c06cf09bd2109bc094f18094a09bb0e00eb09ba0609b309b90909b806c91606c609b703002309b62009b5095a0c00dd09b40f00f200f718094a09b21f09b109533609b009131d095009af0809ae09590106d709ad1406dc09ac17007e09ab2109aa094f13095109a92209a8010e1c06cf09a72b049d09a61206c809a528027309a4
  | 59 => 0x2401cd09e32601e109e22301c809e12d034d09e00d018c09df0a017909de0b004a09dd1e00f5024d37094d09db1909c509da18094a09d91609d8068a0309d7008e0f090d09d61406dc09d517007e09d42109d3094f1f09d209530e00eb09d12e09d002303009cf024015008609ce32085609cd2401cd09cc2601e109cb2301c809ca2d034d09c90d018c09c80a017909c70b003b09c61e00f5024d3409c309c4
  | 60 => 0x2c09c20a0318094a0a021f0a010953360a0009131d095009ff0809fe09590106d709fd1406dc09fc17007e09fb2109fa094f13095109f92209f8010e3109f702481c06cf09f60e00eb09f52e09f402303009f302402b05f109f21609f1068a2805f209f012061d09ef0609ee06c60309ed008e0004e209ec0f090d09eb0904ee09ea20012009e92f01c509e80c09e707320209e609dc15009609e532085609e4
  | 61 => 0x1e00e00a2310005f02501100630a211200690a2010081e0a1f0a004d0a1e0b0053005e1c00c600c437094d0a1b210a1a094f18094a0a191f0a1809530e00eb0a171909c50a16360a1509131c06cf0a141d09500a131309510a12220a11010e310a10024811067c0a0f340a0e0a0616050d0a0d200a0c095a0c00dd0a0b0f00f20a0a12010b0a09060a080119090a0701200304ee00f737094d0a051909c50a04
  | 62 => 0xe00eb0a430c00dd0a420f00f20a41030a4000f70005880a3f1400780a3e0407a10a3d2f0a3c02381d0a3b08be090a1d0a3a36075c0a392c0a38021b2a0a3702090800be0a362e0a350230300a3402400508590a330600ac0a322b0a3102121a00b00a3032089c0a2f2901fd0a2e2301c80a2d2401ce0a2c130a2b0a223101c00a2a2201150a29110a2801aa120a2701b22d04870a260a01790a250b017f0a24
  | 63 => 0x60a6308d71206c80a6236075c0a612b08430a601909c50a5f18094a0a5e340a510a5d160a5c068a030a5b008e0f090d0a5a250a5901d9210a58094f1f0a5709530e00eb0a560c00fa0a55220a5401062f0a5304f737094d0a5231025f04811b0a500a1c16050d0a4f1c0a4d0a4e0600ab08d737094d0a4c1b0a4b0a1c1505190a4a16050d0a49210a48094f18094a0a471909c50a461f0a450953200a44095a
  | 64 => 0x37094d0a832f02350a823102f10a81120a8001b022010c026037094d0a7e1909c50a7d18094a0a7c340a510a7b160a7a068a030a79008e1b0a780a1c1d0a7708be090a1d0a760800be0a7536075c0a74210a73094f1f0a7209530e00eb0a71060a7008d72b08430a6f1206c80a6e200a650a6d2f02350a6c0c0a6b0732220a690a6a310245025d1206c80a680f090d0a671301150a6611010500761b0a640a1c
  | 65 => 0x340a510aa3160aa2068a030aa1008e250aa001d90005880a9f0f090d0a9e1c0a9d0a7f0508590a9c0600ae0a9b2b0a9a04290400090a99200a980a840c00fa0a972f0a9604f7130a950a223101c00a942201150a93110a9201aa120a9101b2100a900a8c0b0a8f0a8e0a002d002a0400090a8d0a002b005f1e0a890a8b1a00fc0a8a32089c0a881a00fd00fb37094d0a872d02290a861a00fc0a852901a60250
  | 66 => 0x220ac20ac31f0102010020010d010c37094d0ac00606c80abf1c0abe06cd3606cf0abd1909c50abc1d0abb08892c0aba021b05059e0ab9210ab8094f300ab7024031067c0ab6100a900ab5130ab401bb2201150a8c37094d0ab21909c50ab1210ab0094f300aaf024018094a0aae1f0aad09532e0aac02300e00eb0aab1b0aaa0a1c36075c0aa91d0aa808be0800be0aa72a0aa602092c0aa5021b090a1d0aa4
  | 67 => 0x16008e051737094d0ae23205830ae12301c70ae02e022c0adf1e00d00ade37094d0add2d0177024c0b0a8f0adb0a002b0ada110ad60ad91008450ad805059e0ad7040009005e06005a005637094d0ad41008450ad31b0ac30ad21e0a890ad11f00ff0ad01400d10acf2e022c0ace3205830acd2301c70acc2d0229024c0606c80aca1c0ac906cd05059e0ac80400090ac73606cf0ac61b0ac50919110ac10ac4
  | 68 => 0x60b030adc04000a0b022b049d0b01330ab30b000b0a8f0aff0a002b0afe110ad60afd220afc0ad518094a0afb2701e80afa1909c50af9210af8094f360af709191a08550af61c06cf0af51d09500af42a02060af31400990af215009f0af11309510af01f0aef0ae3080aee09592c01670aed030aec0ae60f090d0aeb0904ee0aea28016b0ae934051f0ae82001200ae716073206931909c50ae518094a0ae4
  | 69 => 0x2805f20b23200b220235030b21008e0f019d0b200904ee012037094d0b1e34020d0b1d200a5302352504f70b1b240b1a0b19230126037e2504f70b182e03120b170b0a8f0b160a002b0b152d034d0b142301240189120acb0b12060b110adc2b049d0b101b0b0f0b0536075c0b0e1c0b0b0b0d1a0b0c0b0a1500a106d01600ae00ac32089c0b092901fd0b082401510b0734020d0b0615009f0221120acb0b04
  | 70 => 0x330ab30b431909c50b42210b41094f0b0a8f0b400a002b0b3f120acb0b3e110ad60b3d220b3c0ad5060b3b0adc2b049d0b3a050b390b131c08590b382f0b370b1c360b360b1f1d09500b351309510b34340b330b2e1505190b32200b310236030b300ae60f00f20b2f0904ee012037094d0b2d210b2c094f2b049d0b2b360b2a0b1f1d09500b291309510b281909c50b27300b26024018094a0b25160b240693
  | 71 => 0xa0b630b471e00d30b621000fe0b610b00d70b600d00e40b5f040b5e004d050b5d0060010b5c0033020b5b004b07001f001e02008900853201e401e318094a0b57010b5606dc0806d70b550604e20b541b08d70b531a06d00b52040b5100991909c50b500305880b4f16008e0b4e050b4d00b1330ab30b4c360b4b08441d09500b4a090b4906c9070b4800ca02001f0097140b460ae31e00d200d137094d0b44
  | 72 => 0x37094d0b832501d50b821f095a0b812f02350b802e022c02521505190b7e200b7b0b7d37094d0b7c2f0236023437094d0b7a000b790b451909c50b78170b5a0b77140b580b761a06d00b750604e20b74330ab30b7318094a0b720305880b7116008e0b701b08d70b6f360b6e0844210b6d094f1d09500b6c1309510b6b220b6a010e310b69024811067c0b68090b6706c90f00f20b661f01190b650e00420b64
  | 73 => 0x1b08d70ba3360ba208441d09500ba11309510ba0220b9f010e340b9e0b9c200b9d0b7d12010b0b7f37094d0b9b1909c50b9a000b990b450604e20b98330ab30b9718094a0b960305880b9516008e0b941b08d70b93360b9208441d09500b91090b9006c9020b860b8f150b870b8e210b8d094f1309510b8c220b8b010e310b8a02482b05f10b89200b880b8412061d0b7b1700870086050b5b0b8507001d001c
  | 74 => 0x10bc30916020bc2085b0f091b0bc10e07c60bc0330ab30bbf210bbe094f2b0bbd0212200bbc0b7d2f0bbb02381f00f70bba0a0bb90b47120bb50bb8110ad60bb710081e0bb60b0053006037094d0bb42e022c0bb33606cf0bb22a02050bb10800200bb0220ac20baf3101b70bae130bad006911007402581909c50bab18094a0baa000ba90b450305880ba816008e0ba70604e20ba6330ab30ba5210ba4094f
  | 75 => 0xe07c60be3020be2085b0f091b0be1340bd30be0200bdf0b841f00f70bde2e022c0bdd0a0bdc0b47120bdb0bd7220ac20bda130bd900693102450bd811007402580604e20bd6110ad60bd510081e0bd40b0053006037094d0bd2000bd10b450604e20bd00305880bcf1909c50bce1c0bcd0bac1d0bcc0889090a1d0bcb0800200bca0508590bc93606cf0bc818094a0bc716008e0bc61b00cd0bc5040bc40919
  | 76 => 0x3606cf0c030c0c020bf70004a70c012f04550c00160bff06932000de0bfe2b0a840bfd2502540bfc230bfb0bfa24012601240400090bf92903380bf824037e016237094d0bf6330ab30bf51909c50bf4210bf3094f18094a0bf2000bf10b450604e20bf00305880bef16008e0bee1c0bed0bac3606cf0bec0508590beb1d0bea0889090a1d0be90800200be81b00cd0be7040be609192a02050be5010be40916
  | 77 => 0x340c0a0c23160c2206933606cf0c210508590c201b0c1f0895060b0b0c1e1f0c1d0c192000df0c1c2b0a840c1b2504290c1a2a027d0bfc37094d0c180c0c170bf70004a70c162f04550c15340c0a0c14160c1306931b0c120895060b0b0c113606cf0c10330ab30c0f2e022c0c0e2a0c0d0c082000de0c0c2b0a840c0b250254027d37094d0c092002380b7d37094d0c07330ab30c062e022c0c050508590c04
  | 78 => 0x4a70c432f04550c42340c0a0c41160c4006932000df0c3f210c3e094f18094a0c3d0e00eb0c3c1909c50c3b030c3a008e1c0c270c39060c3806cd0904ee0c371206c80c362b049d0c35300c3402402802dc0c330f019b0c32330ab30c312701e80c301d0c2f08c52c0c2e021b0801670c2d220c2c0c291b0a690c2b1301150c2a110103007637094d0c28310245025d0c0c260bf70004a70c252f04550c24
  | 79 => 0x7001b001a37094d0c62210c61094f18094a0c601406dc0c5f0e00eb0c5e300c5d0240330ab30c5c2701e80c5b0c0c5a0bf70004a70c59230bfb0c582604050c572f04550c5624037e0c552d034d0c540d018c0c53170b590c520a00330c511e00f50c503205830c4f340c0a0c4e160c4d06932000df0c4c1909c50c4b030c4a008e2802dc0c490f019b0c481500960c470b004a024d37094d0c450c0c440bf7
  | 80 => 0x2d034d024d37094d0c8218094a0c810c0c800bf70004a70c7f1c0c270c7e060c7d06cd1909c50c7c2f04550c7b340c0a0c7a160c790693030c78008e0904ee0c77360c760c461b075c0c751d09500c74080c7300cf0106d70c72330ab30c712c060b0c702b049d0c6f210c6e094f300c6d02402802dc0c6c2701e80c6b230bfb0c6a2604050c692903380c6824037e0c67020c630c66050c640c650700190173
  | 81 => 0xd018c0ca30a00330ca21e00f50ca10b004a024d37094d0c9f330ab30c9e18094a0c9d0c0c9c0bf70004a70c9b1c0c270c9a060c9906cd1909c50c982f04550c97340c0a0c96160c950693030c94008e0904ee0c931b075c0c921d09500c91080c9000cf0106d70c8f1406dc0c8e3205830c8d2904a10c8c1a02000c8b1206c80c8a2b049d0c8910081e0c880b00530c8715009f0c862401510c851e00d40c84
  | 82 => 0x340c0a0cc3160cc206932000df0cc1210cc0094f18094a0cbf0e00eb0cbe1909c50cbd030cbc008e1c0c270cbb060cba06cd0904ee0cb9300cb802402802dc0cb70f019b0cb6330ab30cb52701e80cb4360cb30c461b075c0cb21d09500cb1080cb000cf0106d70caf1406dc0cae3205830cad250cac0c8317007e0cab2601e10caa2301c70ca9050ca80ca0020ca70c641500960ca62401460ca52d034d0ca4
  | 83 => 0xc0ce30bf70004a70ce22f04550ce1340c0a0ce0160cdf0693030cde008e1c0c270cdd060cdc06cd0904ee0cdb1206c80cda2b049d0cd9330ab30cd82701e80cd7210cd6094f0e00eb0cd52000df0cd42a0cd30cc82c0cd202820801690cd1360ccd0cd01d0ccf08c5220cce0c291b0a6902051b075c020637094d0ccb2d034d0cca340c0a0cc91e00d4024d37094d0cc70c0cc60bf70004a70cc52f04550cc4
  | 84 => 0xc0d030bf72f04550d020004a70d012802dc0d000f019b0cff340c0a0cfe160cfd0693030cfc008e1c0c270cfb060cfa06cd2b049d0cf91206c80cf80904ee0cf71f0ce60cf62e022c0cf50e00e90cf40a0cf30b472000de0cf22502540cf1230bfb0cf02604050cef2d017a0cee0d018c0ced010cec00330806d70ceb130cea0ce71d0ce909512201150ce83609500c2911006300761909c50ce518094a0ce4
  | 85 => 0x2000de0d231906bd0d22030d2105120f090d0d20210d1f0d15130d100d1e0e0d1d0d1c1800ec00e9350d0b0d1b030d1a05120f090d0d191206c80d181800e70d17010d1607ce0806d70ce737094d0d14350d0b0d13340c0a0d122801ef0d1130023d0259350d0b0d0f340c0a0d0e1d0d0d09513606be0d0c2201150c2937094d0d0a18094a0d09210d08094f300d0702401909c50d06330ab30d052701e80d04
  | 86 => 0x2f04550d43340c0a0d423309530d410004a70d40160d3f06932e022c0d3e2000de0d3d2502540d3c230bfb0d3b24037e0d3a060d3906cd090d380d2b0304ee0d37020b860d360100010d35180d3407ce190d33008f210d2c0d3230023d0d310e0d3000e60f0d2f00ef2702570d2e28025c0d2d26040501450e0d1d00e70004a70d2a060d2906cd1206c80d282b049d0d272f04550d26340c0a0d25160d240693
  | 87 => 0x30023d0d633606cf0d621d00c80d61080d6007982c02170d5f13078d0d5e120d5d0d5b220ac20d5c31061d026113078d0d5a110ad600750c0d560d583309530d571607320b8437094d0d553309530d542e022c0d532f04550d520004a70d51340c0a0d50160d4f06932000de0d4e2502540d4d1c0d4c0d463606cf0d4b0508590d4a1b0d4908952b0a840d48060b0b0d472a027d0bfc37094d0d45350d0b0d44
  | 88 => 0x350d0b0d833309530d820c0d560d81340c0a0d80200d7f0d591600da0d7e190d7d0872000d7c0b1c0305880d7b2504f70d7a30023d0d790f0d7800f02706f10d77090d760d731d00c80d750e0d660d741800e608be37094d0d72350d0b0d7130023d0d702a027d0d6f3606cf0d6e1d0d6d06c50800200d6c130d6b0891120d6a006b2201140d6931061d0d682c02640d6728016b017437094d0d65350d0b0d64
  | 89 => 0x1b0d9d0da3040da20919120da10bd7220ac20da031061d0d9f100d9e0a8c1100510258350d0b0d9c3309530d9b0c0d560d9a340c0a0d99200d980d591600da0d97190d960872000d950b1c0305880d943606cf0d93210d920d85180d2c0d910e0d1d0d900f00f40d8f010d8e07ce1d0d8d08bf0806d70d8c0900c80d8b130d880d8a1200690d8911006300732201150d87120d8601091100740ac337094d0d84
  | 90 => 0x300592026137094d0dc2350d0b0dc13606cf0dc01d0dbf06c52c0dbe07bf130dbd08c60f0dbc0dba2100f40dbb30023d02640800200db91d0db806c5210db700f00e00420d8b37094d0db5100db40a8c3309530db30a0db20b472e022c0db1040db009192a02050daf110051025837094d0dad0c0d560dac000dab0b1c2504f70daa0508590da93606cf0da83309530da70a0da60b472e022c0da52a027d0da4
  | 91 => 0x350d0b0de3130de20de03102450de130023d026437094d0ddf350d0b0dde3102450ddd1d08c60ddc2c02170ddb21010e0dda300592026137094d0dd8350d0b0dd73606cf0dd60c0d560dd53309530dd4000dd30b1c340c0a0dd20305880dd1200dd00d591600da0dcf190dce08722b0dcd0dae3102f10dcc120dcb01b0220ac20dca1b0dc90db6090dc80dc31d00c80dc71306a10dc62c02170dc521010e0dc4
  | 92 => 0xe030009120e020bd7220ac20e013102450db6350d0b0dff37094d0dfe3309530dfd0c0d560dfc2f0dfb0dd9200dfa0de71600da0df9190df808720508590df73606cf0df6220dee0df53102450df4100df30a8c110df20ac3120df101092b0df00481000def0a900305880ded110104010137094d0dec3606cf0deb3102450dea130de90de0120de801090906a10dc337094d0de6340b7d023537094d0de4
  | 93 => 0x1800e60255350d0b0e223309530e21000e200e100604e20e1f1c0e0c0e1e1606c60e1d190e1c087202085d0e1b0305880e1a0c0d560e190a0e180b47180d2c0e170e0d1d0e160f00f40e15010e1407ce0d003a004b20010b010a37094d0e1131024602440c0d560e0f3309530e0e0a0e0d0b470b0a8f002b37094d0e0b0508590e0a3606cf0e090c0d560e083309530e070a0e060b471b0e000e05040e040919
  | 94 => 0xc0d560e433309530e42340b7d0b8437094d0e40350d0b0e3f000e3e0e100604e20e3d1c0e0c0e3c1606c60e3b3309530e3a1b08d70e39360e380844220e370e12120e130e36190e3508721d086b0e342c02180e33310e3202481307680e31090e3006bd0305880e2f0c0d560e2e210e230e2d0f0e2c00f00e0e2b0e2a080d5b06d837094d0e29350d0b0e2830023d0e273309530e262e022c0e2527018f0e24
  | 95 => 0x200e630e480b0e620e41210e610e5f0f00f40e600d003d003b37094d0e5e350d0b0e5d200e5c0e48000e5b0e100604e20e5a1c0e0c0e591606c60e583309530e571b08d70e56360e550844220e540e12120e130e53190e5208721d086b0e512c02180e50310e4f02481307680e4e090e4d06bd0305880e4c0c0d560e4b0f0e4a00f00e0e490e2a080d5b06d8000e470e100604e20e461c0e0c0e451606c60e44
  | 96 => 0x30e8305152f0de70e8219085d0e81210e800d15090b860e7f060e7e0e7a2b049d0e7d130e7c0ce71c0e7b0d10220108010711005800570c0e780e761f0e770e6c1600df00dd1f0e750e6c020e740e6019085d0e73210e7200ee000e710a8f0305880e70010e6f00040e00420e6e1807c20e6d16008e00f7350d0b0e6b3309530e6a000e690e100604e20e681c0e0c0e671606c60e66190e65087202085d0e64
  | 97 => 0x180ea30ea10107c20ea20a003500321f0ea00e6c350d0b0e9f020e9e0e60200e790e9d160e9c095a0c0e9b07320004a70e9a030e99051519085d0e9834086e0e972801ef0e962707170e95010e9407ce3301e60e930806d70e922501fb0e91120e900e8a0606c80e8f1c0e8e06cd05059e0e8d3606cf0e8c2b0a840e8b2a027d0bfc1f0e890e6c020e880e60200e790e87160e86095a0c0e8507320004a70e84
  | 98 => 0x200040ec3040ec2000d1606c60ec11b08d70ec0090ebf0c64190ebe0b87080ebd07a91d00bf00ce1a00a1009f150eba0eb91e00d600d5340b7d0eb82f0de70eb73208560eb62401cd0ccc1f0eb40e6c020eb30e6019085d0eb2200e790eb1160eb0095a2f0de70eaf210eae0d150c0ead07320004a70eac030eab05150e0ea60eaa180ea90ea10d0ea40ea80107c20ea70a0033004a1f0ea50e6c1800ed00eb
  | 99 => 0x1f0ee30e6c350d0b0ee23405190ee1210ee000e80b0eb50edf200ede0ebb0c0e780edd000ec80edc2f0edb0b1c160eda068c060ed906cd2b049d0ed81206c80ed7220ed60106360ed50a531d06be0ed41309510ed3190ed00ed2020ed10b87090b8601200107c20ecf0d0ea20ece0a00330ecd0b0eb50ecc200ecb0ebb0c0e780eca02085d0ec90300940048050ec70ebc0107c20ec60604e20ec50305880ec4
  | 100 => 0x27018f01a128019a03c037094d0f01350d0b0f001309510eff220efe010e2c02170efd31026305920b0eb50efb200efa0ebb0c0e780ef91b0dba0ef81d0ef706c908002000ba1f0ef50e6c210ef400e83405190ef3190ef20ef0000ef10ed014007d007c350d0b0eef0b0eb50eee200eed0ebb0c0e780eec160eeb07492801ef0eea030ee9008f0005880ee82f0ee70b1c350d0b0ee637094d0ee530025b03c0
  | 101 => 0x12006d0f23360f1f0f22300f020f212801980f2026018b01a01f0f1e0e6c0c0e780f1d110ad60f1c1c06cf0f1b1b075c0f1a1606c601191f0f180e6c210f1700e80b0eb50f16200f150ebb0c0e780f143405190f131c0f120ee43606cf0f11190f100ef0160ef60f0f33068a0f0e000f0d06932501d50f0c0300920f0b0604e20f0a090f090efc1d00c80f08300f020f072f0f030f062e03120f052801980f04
  | 102 => 0x1309510f43220f42010e2f0f410f32300f400f03360f3f0f021c06cf0f3e120e130f3d060f3c0f1f090f3a0f3b1906bd01200004e20f390d0ea20f380a00330f370b0eb50f36200f350ebb0c0e780f340304ee0f33020b8600481309510f31220f30010e0b0eb50f2f200f2e0ebb0c0e780f2d000f2c0b1c340c0a0f2b0604e20f2a0305880f290200040f283208560f272401cd0f26090f2506c92d034d0f24
  | 103 => 0x3102450f63100f620a8c110f6108450708470f600400500f5f08079700710b0eb50f5d200f5c0ebb0c0e780f5b1200690f5a110ad60f59000f580adc0305880f57080020007337094d0f552b049d0f540004e20f531206c80f522f0f510b1c310f500481220f4f02451c0f4e0b1f0508590f4d1b0b0b0f4c04000a09191f0f4a0e6c150f190f490107c20f480d0ea20f47210f4600e80b0eb50f45200f440ebb
  | 104 => 0xb0eb50f83200f820ebb0c0e780f8134086e0f802801ef0f7f160f7e08722f0ee70f7d030f7c008e0005880b1c0708470f7a0b0eb50f790d003a00721f0f770e6c350d0b0f760b0eb50f75200f740ebb0c0e780f730107c20f72210f7100e81d0f700f4b3606be0f6f060f560f6e130f6a0f6d090f6c0f5e190f6b0a1d1c00c8086b350d0b0f6937094d0f683606be0f670d0ea20f660a00330f652201150f64
  | 105 => 0x806d70fa31d0f9e0fa21b08be0fa11309510fa0220f9f010e110103011d1f0f9d0e6c350d0b0f9c37094d0f9b190f9a0f8a02085d0f99180f780f98210f9700e50b0eb50f96200f950ebb0c0e780f943606be0f93090f6c0f92060f560f91130f900f5e2201150f8f3102450f8e100f8d0a8c1c0f8c086b050c640f8b120f7b01091f0f890e6c350d0b0f88180f780f872707170f863301e60f85210f8400e5
  | 106 => 0x1c0ac20e130f0fc20fae030faf0fc1020fb00fc0210ea60fbf0d0fbe0fbb0107c60fbd0b0a8f0fbc0a002b00491707e90fba320fb90fb7350d0b0fb82601e201df37094d0fb6350d0b0fb51707e90fb41e00e10fb330023d0fb22601e00fb12d0229024f0f091b0fae0f090d0fae0b0eb50fad200fac0ebb0c0e780fab0e0faa0fa903004400421f0fa80e6c350d0b0fa7180f780fa6010fa507ce210fa400e5
  | 107 => 0x30faf0fe304000907dd1f0fe10e6c350d0b0fe00f0fdf0fae030faf0fde210ea60fdd180fdc00ea000fdb0fc30604e20fda090fce0fd91d0fd806c90800200fd73606be0fd6130fd508911b0fd400ba2201140fd31c0fd208d72c0de50fd12b07bf0fd02707c30fcf2504290d73130fcd0fcc1206a105f3030faf0fcb0f0fca0fae000fc90fc30604e20fc8080fc706d8120fc60d5b220fc40fc5360e120de0
  | 108 => 0x191003008f28025c10020910010fed0610000ff92b049d0fff2c016e0ffe27029c0ffd25013d0ffc230bfb0ffb24037e0ffa2604050145020fb00ff8350d0b0ff7090ff60fed130fcd0ff5080ff406d81d0f6c0ff30c0ff20fe20004a70ff10107c60ff01c0fef06cd0708a10fee3606cf089e020fb00fec030faf0feb0c0fea0fe20004a70fe90107c60fe8050c640fe70700190fe60605120fe50800200fe4
  | 109 => 0x18102110230e101410221f00e50e6c0107c21020350d0b101f0e1014101e1f101d0e6c020fb0101c0f101b0fae18101a07ce0d0ea2101921101800e80b003c10172010160ebb0f10150fae1900f400f21f10130e6c37094d1012350d0b10110f10100fae020fb0100f030faf100e210ea6100d0107c6100c30023d100b18100a00ea0c10090fe22f045510080004a71007200e781006340c0a1005161004095a
  | 110 => 0x191028102b201025102a0f10290fae2100f11024201025102721102610240f00f30fae2110161024
  | _ => 0

def proofTable : ResTable := ⟨sourceWords,rowWords,stepWords⟩

end NinePointPentagon.Audit

namespace NinePointPentagon.Audit
theorem part0 : checkPart proofTable 0=true := by decide +kernel
theorem part1 : checkPart proofTable 1=true := by decide +kernel
theorem part2 : checkPart proofTable 2=true := by decide +kernel
theorem part3 : checkPart proofTable 3=true := by decide +kernel
theorem part4 : checkPart proofTable 4=true := by decide +kernel
theorem part5 : checkPart proofTable 5=true := by decide +kernel
theorem part6 : checkPart proofTable 6=true := by decide +kernel
theorem part7 : checkPart proofTable 7=true := by decide +kernel
theorem part8 : checkPart proofTable 8=true := by decide +kernel
theorem part9 : checkPart proofTable 9=true := by decide +kernel
theorem part10 : checkPart proofTable 10=true := by decide +kernel
theorem part11 : checkPart proofTable 11=true := by decide +kernel
theorem part12 : checkPart proofTable 12=true := by decide +kernel
theorem part13 : checkPart proofTable 13=true := by decide +kernel
theorem part14 : checkPart proofTable 14=true := by decide +kernel
theorem part15 : checkPart proofTable 15=true := by decide +kernel
theorem part16 : checkPart proofTable 16=true := by decide +kernel
theorem part17 : checkPart proofTable 17=true := by decide +kernel
theorem part18 : checkPart proofTable 18=true := by decide +kernel
theorem part19 : checkPart proofTable 19=true := by decide +kernel
theorem part20 : checkPart proofTable 20=true := by decide +kernel
theorem part21 : checkPart proofTable 21=true := by decide +kernel
theorem part22 : checkPart proofTable 22=true := by decide +kernel
theorem part23 : checkPart proofTable 23=true := by decide +kernel
theorem part24 : checkPart proofTable 24=true := by decide +kernel
theorem part25 : checkPart proofTable 25=true := by decide +kernel
theorem part26 : checkPart proofTable 26=true := by decide +kernel
theorem part27 : checkPart proofTable 27=true := by decide +kernel
theorem part28 : checkPart proofTable 28=true := by decide +kernel
theorem part29 : checkPart proofTable 29=true := by decide +kernel
theorem part30 : checkPart proofTable 30=true := by decide +kernel
theorem part31 : checkPart proofTable 31=true := by decide +kernel
theorem part32 : checkPart proofTable 32=true := by decide +kernel
theorem part33 : checkPart proofTable 33=true := by decide +kernel
theorem part34 : checkPart proofTable 34=true := by decide +kernel
theorem part35 : checkPart proofTable 35=true := by decide +kernel
theorem part36 : checkPart proofTable 36=true := by decide +kernel
theorem part37 : checkPart proofTable 37=true := by decide +kernel
theorem part38 : checkPart proofTable 38=true := by decide +kernel
theorem part39 : checkPart proofTable 39=true := by decide +kernel
theorem part40 : checkPart proofTable 40=true := by decide +kernel
theorem part41 : checkPart proofTable 41=true := by decide +kernel
theorem part42 : checkPart proofTable 42=true := by decide +kernel
theorem part43 : checkPart proofTable 43=true := by decide +kernel
theorem part44 : checkPart proofTable 44=true := by decide +kernel
theorem part45 : checkPart proofTable 45=true := by decide +kernel
theorem part46 : checkPart proofTable 46=true := by decide +kernel
theorem part47 : checkPart proofTable 47=true := by decide +kernel
theorem part48 : checkPart proofTable 48=true := by decide +kernel
theorem part49 : checkPart proofTable 49=true := by decide +kernel
theorem part50 : checkPart proofTable 50=true := by decide +kernel
theorem part51 : checkPart proofTable 51=true := by decide +kernel
theorem part52 : checkPart proofTable 52=true := by decide +kernel
theorem part53 : checkPart proofTable 53=true := by decide +kernel
theorem part54 : checkPart proofTable 54=true := by decide +kernel
theorem part55 : checkPart proofTable 55=true := by decide +kernel
theorem part56 : checkPart proofTable 56=true := by decide +kernel
theorem part57 : checkPart proofTable 57=true := by decide +kernel
theorem part58 : checkPart proofTable 58=true := by decide +kernel
theorem part59 : checkPart proofTable 59=true := by decide +kernel
theorem part60 : checkPart proofTable 60=true := by decide +kernel
theorem part61 : checkPart proofTable 61=true := by decide +kernel
theorem part62 : checkPart proofTable 62=true := by decide +kernel
theorem part63 : checkPart proofTable 63=true := by decide +kernel
theorem part64 : checkPart proofTable 64=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem validated (q : Fin 65) : checkPart proofTable q=true := by
  fin_cases q
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part48
  · exact part49
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part58
  · exact part59
  · exact part60
  · exact part61
  · exact part62
  · exact part63
  · exact part64

theorem table_certified (σ : ℕ → Bool) : ∃ e : Event, e.valid=true ∧ ∀ l ∈ e.atoms, σ (index l.1)=l.2 :=
  table_implication proofTable (rows_of_parts proofTable validated) (by decide +kernel) σ
end NinePointPentagon.Audit

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H3 := by
  exact NinePointPentagon.geometry_of_pattern NinePointPentagon.Audit.table_certified
