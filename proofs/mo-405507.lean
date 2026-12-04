import OMAStatements.S_mo_405507
import Mathlib
open OMA.S_mo_405507
open scoped unitInterval
open CategoryTheory AlgebraicTopology
namespace Counterexample

open MvPolynomial
open scoped BigOperators

lemma rep_scale {ι : Type} (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (Projectivization.mk ℂ v hv : Proj ι).rep = c • v := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv))
  exact ⟨(c : ℂ), Units.ne_zero c, hc.symm⟩

noncomputable def poly {ι : Type} (l : List ι) : MvPolynomial ι ℂ :=
  (l.map MvPolynomial.X).prod

lemma poly_hom {ι : Type} (l : List ι) : (poly l).IsHomogeneous l.length := by
  induction l with
  | nil => simpa [poly] using (MvPolynomial.isHomogeneous_one _ _ : (1 : MvPolynomial ι ℂ).IsHomogeneous 0)
  | cons i l ih =>
    simpa [poly, Nat.add_comm] using (MvPolynomial.isHomogeneous_X ℂ i).mul ih

lemma poly_zero {ι : Type} (v : ι → ℂ) (l : List ι) :
    eval v (poly l) = 0 ↔ ∃ i ∈ l, v i = 0 := by
  induction l with
  | nil => simp [poly]
  | cons i l ih =>
    change eval v (X i * poly l) = 0 ↔ _
    simp [mul_eq_zero, ih]

def good {ι : Type} (D : Set (List ι)) (v : ι → ℂ) : Prop :=
  ∀ l ∈ D, ∃ i ∈ l, v i = 0

def variety {ι : Type} (D : Set (List ι)) : Set (Proj ι) :=
  {p | good D p.rep}

lemma variety_mk {ι : Type} (D : Set (List ι)) (v : ι → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ variety D ↔ good D v := by
  obtain ⟨c, hc, he⟩ := rep_scale v hv
  change good D _ ↔ _
  rw [he]
  simp [good, Pi.smul_apply, smul_eq_mul, hc]

lemma isVariety {ι : Type} (D : Set (List ι)) : IsProjVariety (variety D) := by
  refine ⟨poly '' D, ?_, ?_⟩
  · rintro _ ⟨l, _, rfl⟩
    exact ⟨l.length, poly_hom l⟩
  · ext p
    change good D p.rep ↔ _
    simpa only [OMA.S_mo_405507.zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image, poly_zero, good]

abbrev Idx := Fin 3
abbrev J := Idx × Bool

def DX : Set (List J) :=
  {l | ∃ a b : J, a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) ∧ l = [a,b]}
def DY : Set (List Idx) := {[0,1,2]}
def DF : Set (List Bool) := {[false,true]}
abbrev XX := variety DX
abbrev YY := variety DY
abbrev FF := variety DF

lemma goodX (v : J → ℂ) : good DX v ↔
    ∀ a b, v a ≠ 0 → v b ≠ 0 → a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  classical
  simp only [good, DX, Set.mem_ofPred_eq]
  constructor
  · intro h a b ha hb hn
    constructor <;> intro he
    · simpa [ha, hb] using h [a,b] ⟨a,b,hn,Or.inl he,rfl⟩
    · simpa [ha, hb] using h [a,b] ⟨a,b,hn,Or.inr he,rfl⟩
  · rintro h l ⟨a,b,hn,hab,rfl⟩
    by_cases ha : v a = 0
    · exact ⟨a, by simp, ha⟩
    by_cases hb : v b = 0
    · exact ⟨b, by simp, hb⟩
    exact (hab.elim (h a b ha hb hn).1 (h a b ha hb hn).2).elim

lemma goodY (v : Idx → ℂ) : good DY v ↔
    ∀ a b c : Idx, a ≠ b → a ≠ c → b ≠ c → v a = 0 ∨ v b = 0 ∨ v c = 0 := by
  have hh : good DY v ↔ v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 := by
    simp [good, DY]
  rw [hh]
  constructor
  · intro h a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> tauto
  · intro h
    exact h 0 1 2 (by decide) (by decide) (by decide)

lemma goodF (v : Bool → ℂ) : good DF v ↔ v false = 0 ∨ v true = 0 := by
  simp [good, DF]

def flipAt (i j : Idx) (b : Bool) : Bool := if i = j then b else !b

@[simp] lemma flipAt_self (i : Idx) (b : Bool) : flipAt i i b = b := by simp [flipAt]

@[simp] lemma flipAt_flipAt (i j : Idx) (b : Bool) :
    flipAt i j (flipAt i j b) = b := by
  by_cases h : i = j <;> simp [flipAt, h]

noncomputable def base (v : J → ℂ) (j : Idx) : ℂ := v (j,false) + v (j,true)
noncomputable def embed (i : Idx) (c : Bool) (u : Idx → ℂ) (j : J) : ℂ :=
  if j.2 = flipAt i j.1 c then u j.1 else 0

@[simp] lemma base_embed (i : Idx) (c : Bool) (u : Idx → ℂ) : base (embed i c u) = u := by
  funext j
  cases h : flipAt i j c <;> simp [base, embed, h]

lemma base_good (v : J → ℂ) (h : good DX v) : good DY (base v) := by
  rw [goodX] at h
  rw [goodY]
  intro a b c hab hac hbc
  by_contra! hh
  have pick (i : Idx) (hi : base v i ≠ 0) : ∃ t : Bool, v (i,t) ≠ 0 := by
    by_contra! hn
    exact hi (by simp [base, hn])
  obtain ⟨s, hs⟩ := pick a hh.1
  obtain ⟨t, ht⟩ := pick b hh.2.1
  obtain ⟨r, hr⟩ := pick c hh.2.2
  have hst := (h _ _ hs ht (fun e => hab (congrArg Prod.fst e))).2
  have hsr := (h _ _ hs hr (fun e => hac (congrArg Prod.fst e))).2
  have htr := (h _ _ ht hr (fun e => hbc (congrArg Prod.fst e))).2
  cases s <;> cases t <;> cases r <;> simp_all

lemma base_ne (v : J → ℂ) (h : good DX v) (hv : v ≠ 0) : base v ≠ 0 := by
  rw [goodX] at h
  obtain ⟨⟨j,b⟩, hj⟩ := Function.ne_iff.mp hv
  have hh : v (j,!b) = 0 := by
    by_contra hn
    exact (h _ _ hj hn (by cases b <;> simp)).1 rfl
  intro he
  have he' := congrFun he j
  cases b <;> simp_all [base]

lemma embed_good (i : Idx) (c : Bool) (u : Idx → ℂ) (hu : good DY u) (hi : u i ≠ 0) :
    good DX (embed i c u) := by
  rw [goodY] at hu
  rw [goodX]
  rintro ⟨j,b⟩ ⟨k,d⟩ hj hk hne
  change (if b = flipAt i j c then u j else 0) ≠ 0 at hj
  change (if d = flipAt i k c then u k else 0) ≠ 0 at hk
  split at hj <;> split at hk <;> try contradiction
  rename_i hb hd
  subst b
  subst d
  have hjk : j ≠ k := by
    intro hh
    subst k
    exact hne rfl
  refine ⟨hjk, ?_⟩
  by_cases hij : i = j
  · have hik : i ≠ k := hij ▸ hjk
    cases c <;> simp [flipAt, hij, hik, hjk, Ne.symm hjk]
  · by_cases hik : i = k
    · cases c <;> simp [flipAt, hij, hik, hjk, Ne.symm hjk]
    · exact (hu i j k hij hik hjk |>.elim hi (Or.elim · hj hk)).elim

lemma split_sheet (v : J → ℂ) (hv : good DX v) (i : Idx) (c : Bool)
    (hi : v (i,c) ≠ 0) : v = embed i c (base v) := by
  rw [goodX] at hv
  have off (j : Idx) : v (j, !flipAt i j c) = 0 := by
    by_contra hn
    by_cases he : i = j
    · subst j
      simp only [flipAt_self] at hn
      exact (hv _ _ hi hn (by cases c <;> simp)).1 rfl
    · have hh : (!flipAt i j c) = c := by simp [flipAt, he]
      rw [hh] at hn
      exact (hv _ _ hi hn (by simp [Prod.ext_iff, he])).2 rfl
  funext j
  rcases j with ⟨j,b⟩
  have ho := off j
  cases h : flipAt i j c <;> cases b <;> simp_all [embed, base]

end Counterexample

namespace Counterexample
open MvPolynomial

lemma mk_scale {ι : Type} (v w : ι → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (c : ℂ) (h : v = c • w) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
  by_cases hc : c = 0
  · exact (hv (by simpa [hc] using h)).elim
  · exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc,h.symm⟩

lemma ne_scale {ι : Type} (v : ι → ℂ) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    c • v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  intro h
  exact mul_ne_zero hc hi (congrFun h i)

lemma base_scale (v : J → ℂ) (c : ℂ) : base (c • v) = c • base v := by
  funext j
  simp [base, Pi.smul_apply, smul_eq_mul, mul_add]

noncomputable def pr (x : XX) : YY :=
  ⟨Projectivization.mk ℂ (base x.1.rep) (base_ne _ x.2 x.1.rep_nonzero),
    (variety_mk _ _ _).mpr (base_good _ x.2)⟩

lemma pr_raw (v : J → ℂ) (hv : v ≠ 0) (hg : good DX v) :
    (pr ⟨Projectivization.mk ℂ v hv, (variety_mk _ _ _).mpr hg⟩).1 =
      Projectivization.mk ℂ (base v) (base_ne _ hg hv) := by
  obtain ⟨c, hc, he⟩ := rep_scale v hv
  apply mk_scale (c := c)
  change base (Projectivization.mk ℂ v hv).rep = _
  rw [he, base_scale]

lemma reg_pr : IsRegular XX YY pr := by
  intro x
  refine ⟨{1}, 1, fun j => X (j,false) + X (j,true), ?_, ?_, ?_, ?_⟩
  · intro f hf
    have he : f = 1 := hf
    subst f
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro h
    simpa using h 1 rfl
  · intro j
    exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
  · intro z hz
    have he : (fun j => eval z.1.rep (X (j,false) + X (j,true))) = base z.1.rep := by
      funext j
      simp [base]
    rw [he]
    exact ⟨base_ne _ z.2 z.1.rep_nonzero, rfl⟩

def chart (i : Idx) : Set (MvPolynomial Idx ℂ) := {X i}
lemma chart_hom (i : Idx) : IsHomogSet (chart i) := by
  intro f hf
  have he : f = X i := hf
  subst f
  exact ⟨1, isHomogeneous_X ℂ i⟩

lemma chart_iff (i : Idx) (p : Proj Idx) : p ∉ OMA.S_mo_405507.zeroLocus (chart i) ↔ p.rep i ≠ 0 := by
  simp [chart, OMA.S_mo_405507.zeroLocus]

lemma chart_raw (i : Idx) (v : Idx → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∉ OMA.S_mo_405507.zeroLocus (chart i) ↔ v i ≠ 0 := by
  obtain ⟨c, hc, he⟩ := rep_scale v hv
  simp [chart_iff, he, Pi.smul_apply, smul_eq_mul, hc]

noncomputable def unit {ι : Type} [DecidableEq ι] (i : ι) (j : ι) : ℂ :=
  if j = i then 1 else 0
lemma unit_ne {ι : Type} [DecidableEq ι] (i : ι) : unit i ≠ 0 := by
  intro h
  simpa [unit] using congrFun h i

noncomputable def axis {ι : Type} [DecidableEq ι] (i : ι) : Proj ι :=
  Projectivization.mk ℂ (unit i) (unit_ne i)

lemma axis_good {ι : Type} [DecidableEq ι] (D : Set (List ι)) (i : ι)
    (h : good D (unit i)) : axis i ∈ variety D := (variety_mk _ _ _).mpr h

lemma axis_F (c : Bool) : axis c ∈ FF := by
  apply axis_good
  rw [goodF]
  cases c <;> simp [unit]

lemma F_cases (p : Proj Bool) (hp : p ∈ FF) : ∃ c : Bool, p = axis c := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp p.rep_nonzero
  have hh := (goodF _).mp hp
  refine ⟨c, ?_⟩
  rw [← Projectivization.mk_rep p]
  apply mk_scale (c := p.rep c)
  funext b
  cases c <;> cases b <;> simp_all [unit, Pi.smul_apply, smul_eq_mul]

noncomputable def outer (u : Idx → ℂ) (w : Bool → ℂ) (j : J) : ℂ := u j.1 * w j.2
lemma outer_ne (u : Idx → ℂ) (w : Bool → ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    outer u w ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hw
  intro h
  exact mul_ne_zero hj hb (congrFun h (j,b))

lemma segre_raw (u : Idx → ℂ) (w : Bool → ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    segre (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ w hw) =
      Projectivization.mk ℂ (outer u w) (outer_ne u w hu hw) := by
  obtain ⟨a, ha, he⟩ := rep_scale u hu
  obtain ⟨b, hb, hf⟩ := rep_scale w hw
  unfold segre
  apply mk_scale (c := a*b)
  simp only [he, hf]
  funext j
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  ring

abbrev Domain (i : Idx) := preimageIn XX YY pr (OMA.S_mo_405507.zeroLocus (chart i))ᶜ
abbrev Target (i : Idx) := segreProd (YY ∩ (OMA.S_mo_405507.zeroLocus (chart i))ᶜ) FF

lemma local_base (i : Idx) (x : Domain i) : base x.1.rep i ≠ 0 :=
  (chart_raw _ _ _).mp x.2.2

noncomputable def pack (i : Idx) (v : J → ℂ) : J → ℂ :=
  outer (base v) (fun b => v (i,b))
noncomputable def unpack (i : Idx) (z : J → ℂ) (j : J) : ℂ :=
  z (j.1, flipAt i j.1 j.2)

lemma unpack_scale (i : Idx) (z : J → ℂ) (a : ℂ) :
    unpack i (a • z) = a • unpack i z := rfl

lemma unpack_outer (i : Idx) (u : Idx → ℂ) (c : Bool) :
    unpack i (outer u (unit c)) = embed i c u := by
  funext j
  have he : flipAt i j.1 j.2 = c ↔ j.2 = flipAt i j.1 c := by
    constructor <;> intro h
    · simpa using congrArg (flipAt i j.1) h
    · simpa using congrArg (flipAt i j.1) h
  simp [unpack, outer, unit, embed, he, mul_ite]

lemma row_embed (i : Idx) (c : Bool) (u : Idx → ℂ) :
    (fun b => embed i c u (i,b)) = u i • unit c := by
  funext b
  simp [embed, unit, Pi.smul_apply, smul_eq_mul, mul_ite]

lemma pack_embed (i : Idx) (c : Bool) (u : Idx → ℂ) :
    pack i (embed i c u) = u i • outer u (unit c) := by
  unfold pack
  rw [base_embed, row_embed]
  funext j
  simp [outer, Pi.smul_apply, smul_eq_mul]
  ring

lemma pack_scale (i : Idx) (v : J → ℂ) (a : ℂ) :
    pack i (a • v) = (a*a) • pack i v := by
  unfold pack
  rw [base_scale]
  funext j
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  ring

lemma pack_ne (i : Idx) (v : J → ℂ) (hi : base v i ≠ 0) : pack i v ≠ 0 := by
  apply outer_ne
  · intro h
    exact hi (congrFun h i)
  · intro h
    exact hi (by simp [base, congrFun h false, congrFun h true])

lemma pick_sheet (i : Idx) (v : J → ℂ) (hi : base v i ≠ 0) :
    ∃ c : Bool, v (i,c) ≠ 0 := by
  by_contra! h
  exact hi (by simp [base, h])

lemma pack_segre (i : Idx) (x : Domain i) :
    ∃ c : Bool, Projectivization.mk ℂ (pack i x.1.rep) (pack_ne _ _ (local_base i x)) =
      segre (pr ⟨x.1,x.2.1⟩).1 (axis c) := by
  obtain ⟨c,hc⟩ := pick_sheet i x.1.rep (local_base i x)
  refine ⟨c, ?_⟩
  change _ = segre (Projectivization.mk ℂ (base x.1.rep) _) (Projectivization.mk ℂ (unit c) _)
  rw [segre_raw]
  apply mk_scale (c := base x.1.rep i)
  conv_lhs => rw [split_sheet _ x.2.1 i c hc]
  exact pack_embed _ _ _

noncomputable def phi (i : Idx) (x : Domain i) : Target i :=
  ⟨Projectivization.mk ℂ (pack i x.1.rep) (pack_ne _ _ (local_base i x)), by
    obtain ⟨c,hc⟩ := pack_segre i x
    exact ⟨(pr ⟨x.1,x.2.1⟩).1, ⟨(pr ⟨x.1,x.2.1⟩).2,x.2.2⟩, axis c, axis_F c,hc⟩⟩

lemma unpack_data (i : Idx) (z : Target i) :
    ∃ a : YY, ∃ c : Bool, ∃ t : ℂ, t ≠ 0 ∧ a.1.rep i ≠ 0 ∧
      z.1 = segre a.1 (axis c) ∧ unpack i z.1.rep = t • embed i c a.1.rep := by
  obtain ⟨p,hp,f,hf,hz⟩ := z.2
  obtain ⟨c,rfl⟩ := F_cases f hf
  have he := segre_raw p.rep (unit c) p.rep_nonzero (unit_ne c)
  rw [Projectivization.mk_rep] at he
  obtain ⟨t,ht,hr⟩ := rep_scale _ (outer_ne p.rep (unit c) p.rep_nonzero (unit_ne c))
  refine ⟨⟨p,hp.1⟩,c,t,ht,(chart_iff _ _).mp hp.2,hz,?_⟩
  rw [hz, axis, he, hr, unpack_scale, unpack_outer]

lemma embed_ne (i : Idx) (c : Bool) (u : Idx → ℂ) (hu : u ≠ 0) :
    embed i c u ≠ 0 := by
  intro h
  apply hu
  rw [← base_embed i c u, h]
  funext j
  simp [base]

noncomputable def psi (i : Idx) (z : Target i) : Domain i := by
  have hn : unpack i z.1.rep ≠ 0 := by
    obtain ⟨a,c,t,ht,hi,hz,he⟩ := unpack_data i z
    rw [he]
    exact ne_scale _ (embed_ne _ _ _ a.1.rep_nonzero) ht
  have hg : good DX (unpack i z.1.rep) := by
    obtain ⟨a,c,t,ht,hi,hz,he⟩ := unpack_data i z
    rw [he]
    simpa [good, Pi.smul_apply, smul_eq_mul, ht] using embed_good i c a.1.rep a.2 hi
  refine ⟨Projectivization.mk ℂ (unpack i z.1.rep) hn, (variety_mk _ _ _).mpr hg, ?_⟩
  change (pr _).1 ∉ OMA.S_mo_405507.zeroLocus (chart i)
  rw [pr_raw _ hn hg, chart_raw]
  obtain ⟨a,c,t,ht,hi,hz,he⟩ := unpack_data i z
  rw [he, base_scale, base_embed]
  exact mul_ne_zero ht hi

lemma reg_phi (i : Idx) : IsRegular (Domain i) (Target i) (phi i) := by
  intro x
  refine ⟨{1}, 2, fun j => (X (j.1,false) + X (j.1,true)) * X (i,j.2), ?_, ?_, ?_, ?_⟩
  · intro f hf
    have he : f = 1 := hf
    subst f
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro h
    simpa using h 1 rfl
  · intro j
    exact ((isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
  · intro z hz
    have he : (fun j : J => eval z.1.rep ((X (j.1,false) + X (j.1,true)) * X (i,j.2))) =
        pack i z.1.rep := by
      funext j
      simp [pack, outer, base]
    rw [he]
    exact ⟨pack_ne _ _ (local_base i z), rfl⟩

lemma reg_psi (i : Idx) : IsRegular (Target i) (Domain i) (psi i) := by
  intro x
  refine ⟨{1}, 1, fun j => X (j.1,flipAt i j.1 j.2), ?_, ?_, ?_, ?_⟩
  · intro f hf
    have he : f = 1 := hf
    subst f
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro h
    simpa using h 1 rfl
  · intro j
    exact isHomogeneous_X ℂ _
  · intro z hz
    simp only [eval_X]
    have hn : unpack i z.1.rep ≠ 0 := by
      obtain ⟨a,c,t,ht,hi,hz,he⟩ := unpack_data i z
      rw [he]
      exact ne_scale _ (embed_ne _ _ _ a.1.rep_nonzero) ht
    exact ⟨hn, rfl⟩

lemma left_inv (i : Idx) : Function.LeftInverse (psi i) (phi i) := by
  intro x
  apply Subtype.ext
  obtain ⟨c,hc⟩ := pick_sheet i x.1.rep (local_base i x)
  obtain ⟨t,ht,he⟩ := rep_scale (pack i x.1.rep) (pack_ne _ _ (local_base i x))
  rw [← Projectivization.mk_rep x.1]
  apply mk_scale (c := t * base x.1.rep i)
  change unpack i (Projectivization.mk ℂ (pack i x.1.rep) _).rep = _
  rw [he, unpack_scale]
  have hs := split_sheet _ x.2.1 i c hc
  conv_lhs => rw [hs, pack_embed, unpack_scale, unpack_outer, ← hs]
  rw [smul_smul]

lemma right_inv (i : Idx) : Function.RightInverse (psi i) (phi i) := by
  intro z
  apply Subtype.ext
  obtain ⟨a,c,t,ht,hi,hz,he⟩ := unpack_data i z
  obtain ⟨r,hr,hrep⟩ := rep_scale (unpack i z.1.rep) (by
    rw [he]
    exact ne_scale _ (embed_ne _ _ _ a.1.rep_nonzero) ht)
  rw [hz]
  change Projectivization.mk ℂ (pack i (psi i z).1.rep) _ =
    segre a.1 (Projectivization.mk ℂ (unit c) (unit_ne c))
  conv_rhs => rw [← Projectivization.mk_rep a.1, segre_raw]
  apply mk_scale (c := (r*r) * ((t*t) * a.1.rep i))
  change pack i (Projectivization.mk ℂ (unpack i z.1.rep) _).rep = _
  rw [hrep, he, pack_scale, pack_scale, pack_embed, smul_smul, smul_smul, mul_assoc (r*r) (t*t)]

lemma locally_trivial : IsZariskiLocTriv XX YY FF pr := by
  refine ⟨reg_pr, ?_⟩
  intro y
  obtain ⟨i,hi⟩ := Function.ne_iff.mp y.1.rep_nonzero
  refine ⟨chart i, chart_hom i, (chart_iff _ _).mpr hi, phi i, psi i,
    left_inv i, right_inv i, reg_phi i, reg_psi i, ?_⟩
  intro x
  obtain ⟨c,hc⟩ := pack_segre i x
  exact ⟨axis c, axis_F c,hc⟩

end Counterexample

namespace Counterexample

lemma good_mono {ι : Type} {D : Set (List ι)} {v w : ι → ℂ}
    (hv : good D v) (hw : ∀ i, v i = 0 → w i = 0) : good D w := by
  intro l hl
  obtain ⟨i,hi,hz⟩ := hv l hl
  exact ⟨i,hi,hw i hz⟩

lemma unit_goodX (j : J) : good DX (unit j) := by
  rw [goodX]
  intro a b ha hb hn
  have ha' : a = j := by simpa [unit] using ha
  have hb' : b = j := by simpa [unit] using hb
  exact (hn (ha'.trans hb'.symm)).elim

lemma joined_axis {ι : Type} [DecidableEq ι] (D : Set (List ι))
    (v : ι → ℂ) (hv : good D v) (i : ι) (hi : v i ≠ 0) :
    letI : TopologicalSpace (variety D : Type) := (space (variety D)).str
    Joined (⟨axis i, axis_good D i (good_mono hv (by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [unit,hji]))⟩ : variety D)
      ⟨Projectivization.mk ℂ v (Function.ne_iff.mpr ⟨i,hi⟩),
        (variety_mk _ _ _).mpr hv⟩ := by
  letI : TopologicalSpace (Proj ι) := projTop ι
  letI : TopologicalSpace (variety D) := (space (variety D)).str
  let w (t : unitInterval) (j : ι) : ℂ :=
    if j = i then v i else ((t : ℝ) : ℂ) * v j
  have hw (t : unitInterval) : w t ≠ 0 := by
    intro h
    exact hi (by simpa [w] using congrFun h i)
  have hg (t : unitInterval) : good D (w t) := by
    apply good_mono hv
    intro j hj
    by_cases h : j = i <;> simp_all [w]
  have hcont : Continuous fun t : unitInterval => w t := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simpa [w,h] using (continuous_const : Continuous fun _ : unitInterval => v i)
    · have hc : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      simp only [w, if_neg h]
      exact continuous_mul.comp (hc.prodMk (continuous_const (y := v j)))
  let f (t : unitInterval) : variety D :=
    ⟨Projectivization.mk ℂ (w t) (hw t), (variety_mk _ _ _).mpr (hg t)⟩
  have hf : Continuous f :=
    (continuous_coinduced_rng.comp (hcont.subtype_mk hw)).subtype_mk _
  refine ⟨⟨⟨f,hf⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    apply mk_scale (c := v i)
    funext j
    by_cases h : j = i <;> simp [w,unit,h,Pi.smul_apply,smul_eq_mul]
  · apply Subtype.ext
    apply mk_scale (c := 1)
    funext j
    by_cases h : j = i <;> simp [w,h]

lemma edge_X (a b : J) (h₁ : a.1 ≠ b.1) (h₂ : a.2 ≠ b.2) :
    letI : TopologicalSpace (XX : Type) := (space XX).str
    Joined (⟨axis a, axis_good DX a (unit_goodX a)⟩ : XX)
      ⟨axis b, axis_good DX b (unit_goodX b)⟩ := by
  letI : TopologicalSpace (XX : Type) := (space XX).str
  have hab : a ≠ b := fun h => h₁ (congrArg Prod.fst h)
  let v : J → ℂ := unit a + unit b
  have ha : v a ≠ 0 := by simp [v,unit,hab]
  have hb : v b ≠ 0 := by simp [v,unit,Ne.symm hab]
  have hs (j : J) (hj : v j ≠ 0) : j = a ∨ j = b := by
    by_contra! h
    exact hj (by simp [v,unit,h.1,h.2])
  have hg : good DX v := by
    rw [goodX]
    intro j k hj hk hne
    rcases hs j hj with rfl | rfl <;> rcases hs k hk with rfl | rfl
    · contradiction
    · exact ⟨h₁,h₂⟩
    · exact ⟨Ne.symm h₁,Ne.symm h₂⟩
    · contradiction
  exact (joined_axis DX v hg a ha).trans (joined_axis DX v hg b hb).symm

lemma conn_X : PathConnectedSpace (space XX) := by
  letI : TopologicalSpace (XX : Type) := (space XX).str
  let p (a : J) : XX := ⟨axis a, axis_good DX a (unit_goodX a)⟩
  have e (a b : J) (h₁ : a.1 ≠ b.1) (h₂ : a.2 ≠ b.2) : Joined (p a) (p b) :=
    edge_X a b h₁ h₂
  have h0 : Joined (p (0,false)) (p (0,false)) := Joined.refl _
  have h1 : Joined (p (0,false)) (p (1,true)) := e _ _ (by decide) (by decide)
  have h2 : Joined (p (0,false)) (p (2,false)) := h1.trans (e _ _ (by decide) (by decide))
  have h3 : Joined (p (0,false)) (p (0,true)) := h2.trans (e _ _ (by decide) (by decide))
  have h4 : Joined (p (0,false)) (p (1,false)) := h3.trans (e _ _ (by decide) (by decide))
  have h5 : Joined (p (0,false)) (p (2,true)) := h4.trans (e _ _ (by decide) (by decide))
  have ha (a : J) : Joined (p (0,false)) (p a) := by
    obtain ⟨j,b⟩ := a
    fin_cases j <;> cases b <;> assumption
  have hx (x : XX) : Joined (p (0,false)) x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp x.1.rep_nonzero
    have hh := joined_axis DX x.1.rep x.2 i hi
    have he : (⟨Projectivization.mk ℂ x.1.rep (Function.ne_iff.mpr ⟨i,hi⟩),
        (variety_mk _ _ _).mpr x.2⟩ : XX) = x := Subtype.ext (Projectivization.mk_rep x.1)
    rw [he] at hh
    exact (ha i).trans hh
  exact ⟨⟨p (0,false)⟩, fun x y => (hx x).symm.trans (hx y)⟩

end Counterexample

namespace Counterexample

lemma axis_rep_ne {ι : Type} [DecidableEq ι] (i j : ι) :
    (axis i).rep j ≠ 0 ↔ j = i := by
  obtain ⟨c,hc,he⟩ := rep_scale (unit i) (unit_ne i)
  change (Projectivization.mk ℂ (unit i) (unit_ne i)).rep j ≠ 0 ↔ _
  rw [he]
  by_cases h : j = i <;> simp [unit,h,Pi.smul_apply,smul_eq_mul,hc]

lemma axis_inj {ι : Type} [DecidableEq ι] : Function.Injective (axis (ι := ι)) := by
  intro i j h
  have hn := (axis_rep_ne i i).mpr rfl
  rw [h] at hn
  exact (axis_rep_ne j i).mp hn

lemma proj_open {ι : Type} (i : ι) :
    letI := projTop ι
    IsOpen {p : Proj ι | p.rep i ≠ 0} := by
  letI := projTop ι
  let f (v : {v : ι → ℂ // v ≠ 0}) : Proj ι := Projectivization.mk ℂ v.1 v.2
  have h : Topology.IsCoinducing f := ⟨rfl⟩
  apply h.isOpen_preimage.mp
  have he : f ⁻¹' {p : Proj ι | p.rep i ≠ 0} =
      {v : {v : ι → ℂ // v ≠ 0} | v.1 i ≠ 0} := by
    ext v
    obtain ⟨c,hc,hs⟩ := rep_scale v.1 v.2
    change (Projectivization.mk ℂ v.1 v.2).rep i ≠ 0 ↔ _
    simp [hs, Pi.smul_apply, smul_eq_mul,hc]
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma discrete_F : DiscreteTopology (space FF) := by
  letI : TopologicalSpace (Proj Bool) := projTop Bool
  change DiscreteTopology (FF : Type)
  letI : TopologicalSpace (FF : Type) := (space FF).str
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨c,hc⟩ := F_cases x.1 x.2
  have he : ({x} : Set FF) = Subtype.val ⁻¹' {p : Proj Bool | p.rep c ≠ 0} := by
    ext y
    obtain ⟨b,hb⟩ := F_cases y.1 y.2
    change y = x ↔ y.1.rep c ≠ 0
    rw [hb, axis_rep_ne]
    constructor
    · intro h
      apply Eq.symm
      apply axis_inj
      rw [← hb, ← hc, h]
    · intro h
      apply Subtype.ext
      rw [hb,hc,h]
  rw [he]
  exact (proj_open c).preimage continuous_subtype_val

noncomputable def FEquiv : Bool ≃ space FF :=
  Equiv.ofBijective (fun b => ⟨axis b, axis_F b⟩) ⟨
    fun _ _ h => axis_inj (congrArg Subtype.val h),
    fun x => by
      obtain ⟨c,hc⟩ := F_cases x.1 x.2
      exact ⟨c,Subtype.ext hc.symm⟩⟩

noncomputable def FComponents : ZerothHomotopy (space FF) ≃ Bool := by
  letI := discrete_F
  refine (Equiv.ofBijective ZerothHomotopy.mk ?_).symm.trans FEquiv.symm
  constructor
  · intro x y h
    obtain ⟨p⟩ : Joined x y := Quotient.exact h
    have hh := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) p.continuous
      (x := 0) (y := 1)
    simpa using hh
  · intro q
    exact Quotient.inductionOn q (fun x => ⟨x,rfl⟩)

lemma betti_zero {ι : Type} (V : Set (Proj ι)) [Fintype (ZerothHomotopy (space V))] :
    bmBetti V 0 = Fintype.card (ZerothHomotopy (space V)) := by
  classical
  let R := ModuleCat.of ℚ ℚ
  let e := (space V).singularHomology₀Iso R ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy (space V) => R)
  unfold bmBetti
  rw [e.toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (DirectSum (ZerothHomotopy (space V)) (fun _ => ℚ)) = _
  simp

end Counterexample

open Counterexample in
theorem OMA.solution : type_of% @OMA.S_mo_405507.main := by
  classical
  intro h
  letI : Fintype J := inferInstanceAs (Fintype (Fin 3 × Bool))
  letI : Fintype Idx := inferInstanceAs (Fintype (Fin 3))
  have he := h J Idx Bool XX YY FF pr (isVariety DX) (isVariety DY) (isVariety DF) locally_trivial
  have h0 := congrArg (PowerSeries.constantCoeff (R := ℕ)) he
  simp only [map_mul] at h0
  change PowerSeries.constantCoeff (poincare Counterexample.XX) =
    PowerSeries.constantCoeff (poincare Counterexample.YY) *
    PowerSeries.constantCoeff (poincare Counterexample.FF) at h0
  simp only [poincare, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk] at h0
  letI := Counterexample.conn_X
  letI : Fintype (ZerothHomotopy (space Counterexample.XX)) := Fintype.ofSubsingleton (Classical.choice inferInstance)
  letI : Fintype (ZerothHomotopy (space Counterexample.FF)) :=
    Fintype.ofEquiv Bool Counterexample.FComponents.symm
  rw [Counterexample.betti_zero Counterexample.XX, Counterexample.betti_zero Counterexample.FF,
    Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance, fun _ => Subsingleton.elim _ _⟩,
    Fintype.card_congr Counterexample.FComponents] at h0
  simp at h0 <;> omega
