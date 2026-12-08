import OMAStatements.S_oeis_a304178

namespace Profiles304178
open OMA.S_oeis_a304178
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def Sh {n : ℕ} (s : P n) (d : ℕ) := ∀ i j : Fin n, j.val=i.val+d → (s j).val=(s i).val+d
abbrev Up {n} (s : P n) := ∀ i j : Fin n, i.val=0 → j.val+1=n → (s i).val ≤ (s j).val
def R {n : ℕ} (s : P n) (d v : ℤ) := ∀ i j : Fin n, (j.val : ℤ)-i.val=d ↔ ((s j).val : ℤ)-(s i).val=v
def flip {n} (s : P n) := s.trans Fin.revPerm
lemma up_flip {n} {s : P n} (h : ¬Up s) : Up (flip s) := by
  unfold Up at h; push_neg at h
  obtain ⟨i,j,hi,hj,he⟩ := h
  intro a b ha hb
  have h1 : a=i := Fin.ext (by omega)
  have h2 : b=j := Fin.ext (by omega)
  subst a; subst b
  simp only [flip,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
  have := (s i).isLt; have := (s j).isLt; omega
lemma sh0 {n} (s : P n) : Sh s 0 := by intro i j h; simp at h; simp [Fin.ext h]
lemma shge {n d} (s : P n) (h : n ≤ d) : Sh s d := by intro i j e; have := j.isLt; omega
lemma sh_add {n d e} {s : P n} (a : Sh s d) (b : Sh s e) : Sh s (d+e) := by
  intro i j hj
  let k : Fin n := ⟨i.val+d,by have := j.isLt; omega⟩
  have h1 := a i k rfl; have h2 := b k j (by dsimp [k]; omega); omega
lemma reflect {n} {s : P n} {d v : ℤ} : R (flip s) d (-v) ↔ R s d v := by
  apply forall₂_congr; intro i j
  simp only [flip,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
  have := (s i).isLt; have := (s j).isLt; omega
lemma swap {n} {s : P n} {d v : ℤ} : R s (-d) (-v) ↔ R s d v := by
  constructor <;> intro h i j <;> have := h j i <;> omega

def line (n : ℕ) (t : ℤ) := {k : Fin n × Fin n // (k.2.val : ℤ)-k.1.val=t}
lemma line_card (n : ℕ) (t : ℤ) : Nat.card (line n t) = n-t.natAbs := by
  have aux (d : ℕ) : Nat.card (line n d) = n-d := by
    rw [←Nat.card_fin (n-d)]; apply Nat.card_congr
    exact { toFun := fun ⟨⟨i,j⟩,h⟩ => ⟨i.val,by dsimp at h; have := j.isLt; omega⟩
            invFun := fun k => ⟨(⟨k.val,by have := k.isLt; omega⟩,⟨k.val+d,by have := k.isLt; omega⟩),by dsimp; omega⟩
            left_inv := by rintro ⟨⟨i,j⟩,h⟩; apply Subtype.ext; apply Prod.ext; rfl; apply Fin.ext; change i.val+d=j.val; dsimp at h; omega
            right_inv := fun _ => rfl }
  cases t with
  | ofNat t => exact aux t
  | negSucc t =>
    rw [show (Int.negSucc t).natAbs=t+1 from rfl,←aux (t+1)]; apply Nat.card_congr
    exact { toFun := fun ⟨⟨i,j⟩,h⟩ => ⟨(j,i),by dsimp at *; omega⟩
            invFun := fun ⟨⟨i,j⟩,h⟩ => ⟨(j,i),by dsimp at *; omega⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
lemma line_equal {n} {s : P n} {d v : ℤ} (h : R s d v) : n-d.natAbs=n-v.natAbs := by
  rw [←line_card,←line_card]; apply Nat.card_congr
  exact { toFun := fun ⟨⟨i,j⟩,p⟩ => ⟨(s i,s j),(h i j).mp p⟩
          invFun := fun ⟨⟨i,j⟩,p⟩ => ⟨(s.symm i,s.symm j),(h _ _).mpr (by simpa using p)⟩
          left_inv := by rintro ⟨⟨i,j⟩,p⟩; apply Subtype.ext; simp
          right_inv := by rintro ⟨⟨i,j⟩,p⟩; apply Subtype.ext; simp }
lemma sh_rel {n d} {s : P n} : Sh s d ↔ R s d d := by
  constructor
  · intro h i j
    let p : Equiv.Perm (Fin n × Fin n) := s.prodCongr s
    have u (x : Fin n × Fin n) (hx : (x.2.val : ℤ)-x.1.val = d) : (((p x).2).val : ℤ)-(p x).1.val=d := by
      have e := h x.1 x.2 (by omega)
      change ((s x.2).val : ℤ)-(s x.1).val=d; omega
    constructor
    · exact u (i,j)
    · intro e
      have hh := Equiv.Perm.perm_symm_on_of_perm_on_finite (f := p) (p := fun x => (x.2.val : ℤ)-x.1.val=d) u (x := p (i,j)) e
      simpa only [Equiv.symm_apply_apply] using hh
  · intro h i j e; have := (h i j).mp (by omega); omega
lemma low {n d} {s : P n} (h : Sh s d) (k : Fin n) (hk : k.val<n-d) : (s k).val<n-d := by
  let j : Fin n := ⟨k.val+d,by omega⟩
  have he := h k j rfl; have := (s j).isLt; omega
lemma preserves_cut {n d} {s : P n} (h : Sh s d) (i : Fin n) : (s i).val<n-d ↔ i.val<n-d := by
  refine ⟨fun e => ?_,low h i⟩
  have hc := Equiv.Perm.perm_symm_on_of_perm_on_finite (f := s) (p := fun k : Fin n => k.val<n-d) (low h) e
  simpa only [Equiv.symm_apply_apply] using hc
lemma sh_order {n d} {s : P n} (hd : 0<d) (hlt : d<n) (h : Sh s d) {i j : Fin n} (hi : i.val=0) (hj : j.val+1=n) : (s i).val < (s j).val := by
  have h1 := low h i (by omega); have h2 := preserves_cut h j; omega
lemma small_r {n} {s : P n} (hu : Up s) (d v : ℤ) (hd : d.natAbs<n) : R s d v ↔ (d=v ∧ Sh s d.natAbs) := by
  have base (k : ℕ) (hk : k<n) (z : ℤ) : R s k z ↔ (↑k=z ∧ Sh s k) := by
    refine ⟨fun h => ?_,fun ⟨e,hh⟩ => e ▸ sh_rel.mp hh⟩
    have he := line_equal h; rw [Int.natAbs_natCast] at he
    have hz : z.natAbs=k := by omega
    have eq : z=k ∨ z = -(k : ℤ) := by omega
    rcases eq with rfl|rfl
    · exact ⟨rfl,sh_rel.mpr h⟩
    by_cases h0 : k=0
    · subst k; simpa using And.intro (rfl : (0:ℤ)=0) (sh0 s)
    have HR : R (flip s) k k := by simpa using (reflect.mpr h)
    let i : Fin n := ⟨0,by omega⟩; let j : Fin n := ⟨n-1,by omega⟩
    have hi : i.val=0 := rfl
    have hj : j.val+1=n := by dsimp [j]; omega
    have hn := sh_order (by omega : 0<k) hk (sh_rel.mpr HR) hi hj
    have he := hu i j hi hj
    simp only [flip,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev] at hn
    have := (s i).isLt; have := (s j).isLt; omega
  cases d with
  | ofNat d => exact base d hd v
  | negSucc d =>
    have h := base (d+1) hd (-v); rw [←swap,neg_neg] at h
    change R s (-(↑(d+1 : ℕ):ℤ)) v ↔ -((↑(d+1 : ℕ):ℤ))=v ∧ Sh s (d+1)
    rw [h,neg_eq_iff_eq_neg]
lemma large_r {n} (s : P n) (d v : ℤ) (hd : n ≤ d.natAbs) : R s d v ↔ n ≤ v.natAbs := by
  constructor
  · intro h; have := line_equal h; omega
  · intro hv i j; have := i.isLt; have := j.isLt; have := (s i).isLt; have := (s j).isLt; omega
lemma contains_flip {n m} {s : P n} {p : P m} (h : containsHertzsprung s p) : containsHertzsprung (flip s) (flip p) := by
  obtain ⟨d,hd,c,h⟩ := h
  refine ⟨d,hd,(m : ℤ)-n-c,fun i => ?_⟩; have hi := h i
  simp only [flip, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
  have h1 := (s i).isLt; have h2 := (p ⟨d+i.val,by have := i.isLt; omega⟩).isLt; omega
lemma flip_flip {n} (p : P n) : flip (flip p)=p := by ext i; simp [flip]
lemma flip_av {n} (s : P n) : avoidanceCount s=avoidanceCount (flip s) := by
  funext m; apply Nat.card_congr
  exact { toFun := fun p => ⟨flip p.val,fun h => p.prop (by simpa only [flip_flip] using contains_flip h)⟩
          invFun := fun p => ⟨flip p.val,fun h => p.prop (by simpa only [flip_flip] using contains_flip h)⟩
          left_inv := fun _ => Subtype.ext (flip_flip _), right_inv := fun _ => Subtype.ext (flip_flip _) }

abbrev I (n m : ℕ) := {d : Fin (m+1) // d.val+n ≤ m}
abbrev Mark (n m : ℕ) := I n m × I n m
def x {n m} (b : Mark n m) : ℤ := b.1.val.val
def y {n m} (b : Mark n m) : ℤ := b.2.val.val
def idx {n m} (d : I n m) (i : Fin n) : Fin m := ⟨d.val.val+i.val,by have := d.property; have := i.isLt; omega⟩
def atMark {n m} (s : P n) (p : P m) (b : Mark n m) := ∀ i, p (idx b.1 i)=idx b.2 (s i)
def fits {n m} (s : P n) (b e : Mark n m) := ∀ i j, idx b.1 i=idx e.1 j ↔ idx b.2 (s i)=idx e.2 (s j)
def good {n m} (s : P n) (U : Finset (Mark n m)) := ∀ i ∈ U, ∀ j ∈ U, fits s i j
def geom {n m} (s : P n) (U : Finset (Mark n m)) := ∀ i ∈ U, ∀ j ∈ U, x j-x i=y j-y i ∧ Sh s (x j-x i).natAbs
def event {n m} (s : P n) (b : Mark n m) : Finset (P m) := Finset.univ.filter (fun p => ∀ i, p (idx b.1 i)=idx b.2 (s i))
def term {n m} (s : P n) (U : Finset (Mark n m)) : ℤ := (-1)^U.card * (U.inf (event s)).card
lemma mem_t {n m} (r : P n) (U : Finset (Mark n m)) (p : P m) : p ∈ U.inf (event r) ↔ ∀ b ∈ U, atMark r p b := by simp [Finset.mem_inf,event,atMark]
lemma sound {n m} (r : P n) (U : Finset (Mark n m)) {p : P m} (hp : p ∈ U.inf (event r)) : good r U := by
  intro b hb e he i j; rw [← (mem_t r U p).mp hp b hb i,← (mem_t r U p).mp hp e he j,p.injective.eq_iff]
lemma fits_r {n m} (s : P n) (i j : Mark n m) : fits s i j ↔ R s (x j-x i) (y j-y i) := by
  unfold fits R; constructor <;> intro h a b <;> have hh := h b a <;> simp only [idx,Fin.mk.injEq,x,y] at * <;> omega
lemma contains_iff_mark {n m} (hn : 0<n) (s : P n) (p : P m) : containsHertzsprung s p ↔ ∃ b : Mark n m, atMark s p b := by
  constructor
  · rintro ⟨d,h,c,hf⟩
    let i := s.symm ⟨0,hn⟩; let k := s.symm ⟨n-1,by omega⟩
    have hh := hf i; have hk := hf k
    have hz : (s i).val=0 := by simp [i]
    have hz' : (s k).val=n-1 := by simp [k]
    have htop := (p ⟨d+k.val,by have := k.isLt; omega⟩).isLt
    refine ⟨(⟨⟨d,by omega⟩,h⟩,⟨⟨c.toNat,by omega⟩,by dsimp; omega⟩),fun j => ?_⟩
    apply Fin.ext; dsimp [idx]; have := hf j; omega
  · rintro ⟨b,h⟩; refine ⟨b.1.val,b.1.property,b.2.val.val,fun i => ?_⟩
    have := congrArg Fin.val (h i); dsimp [idx] at this; omega
lemma common_relabelling {α β : Type} [Finite α] (f g : α → β) (h : ∀ i j, f i=f j ↔ g i=g j) : ∃ e : Equiv.Perm β, ∀ i, e (f i)=g i := by
  classical
  let u (x : Set.range f) := x.property.choose
  have hu (x : Set.range f) : f (u x)=x.val := x.property.choose_spec
  have hg : Function.Injective (fun x : Set.range f => g (u x)) := by
    intro x y eq; apply Subtype.ext; simpa only [hu] using (h _ _).mpr eq
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun x : Set.range f => x.val) (fun x => g (u x)) Subtype.val_injective hg
  exact ⟨e,fun i => (he ⟨f i,i,rfl⟩).trans ((h _ _).mp (hu ⟨f i,i,rfl⟩))⟩
lemma nonzero {n m} (s : P n) (U : Finset (Mark n m)) : term s U ≠ 0 ↔ good s U := by
  classical
  have pos : term s U ≠ 0 ↔ (U.inf (event s)).Nonempty := by simp [term,Finset.nonempty_iff_ne_empty]
  rw [pos]; constructor
  · rintro ⟨p,h⟩; exact sound s U h
  · intro h
    let A := (b : U) × Fin n
    let f (k : A) := idx k.1.val.1 k.2
    let g (k : A) := idx k.1.val.2 (s k.2)
    obtain ⟨p,hp⟩ := common_relabelling f g (fun i j => h _ i.1.prop _ j.1.prop _ _)
    exact ⟨p,(mem_t _ _ _).mpr (fun b hb i => hp ⟨⟨b,hb⟩,i⟩)⟩
lemma terms {n m} (s t : P n) (U : Finset (Mark n m)) (H : good s U ↔ good t U) : term s U=term t U := by
  classical
  by_cases hf : good s U
  · let A := (b : U) × Fin n
    let v (r : P n) (k : A) := idx k.1.val.2 (r k.2)
    have hv (i j : A) : v s i=v s j ↔ v t i=v t j := (hf _ i.1.prop _ j.1.prop _ _).symm.trans ((H.mp hf) _ i.1.prop _ j.1.prop _ _)
    obtain ⟨e,he⟩ := common_relabelling (v s) (v t) hv
    have apply_e (b : Mark n m) (hb : b ∈ U) (i : Fin n) : e (idx b.2 (s i))=idx b.2 (t i) := he ⟨⟨b,hb⟩,i⟩
    unfold term; congr 2; apply Finset.card_bij' (fun p _ => p.trans e) (fun p _ => p.trans e.symm)
    · intro p _; ext i; simp
    · intro p _; ext i; simp
    · intro p hp; apply (mem_t t U _).mpr; intro b hb i
      exact (congrArg e ((mem_t s U p).mp hp b hb i)).trans (apply_e b hb i)
    · intro p hp; apply (mem_t s U _).mpr; intro b hb i
      apply e.injective; simp only [Equiv.trans_apply,Equiv.apply_symm_apply,apply_e b hb]; exact (mem_t t U p).mp hp b hb i
  · have hS := (nonzero s U).not.mpr hf; have hT := (nonzero t U).not.mpr (hf ∘ H.mpr); simp_all
lemma avoid_ie {n m} (hn : 0<n) (s : P n) : (avoidanceCount s m : ℤ) = ∑ U : Finset (Mark n m), term s U := by
  classical
  unfold term; have h1 := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Mark n m)) (event s)
  rw [Finset.powerset_univ] at h1
  rw [←h1]; apply congrArg (Nat.cast : ℕ → ℤ); unfold avoidanceCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext p
  simp [Finset.mem_inf,contains_iff_mark hn,event,atMark]
lemma pt_ext {n m} {a b : Mark n m} (hx : x a=x b) (hy : y a=y b) : a=b := by
  unfold x at hx; unfold y at hy; apply Prod.ext <;> apply Subtype.ext <;> apply Fin.ext
  · exact_mod_cast hx
  · exact_mod_cast hy
lemma bounds {n d} (a : Mark n (n+d)) : 0 ≤ x a ∧ x a ≤ d ∧ 0 ≤ y a ∧ y a ≤ d := by
  have := a.1.prop; have := a.2.prop; dsimp [x,y] at *; omega
lemma isolated {n d} {s t : P n} (hprev : ∀ k<d, Sh s k ↔ Sh t k) {l r : Mark n (n+d)}
    (hl : x l=0 ∧ y l=0) (hr : x r=d ∧ y r=d) {U : Finset (Mark n (n+d))} (hu : U ≠ {l,r}) (hg : geom s U) : geom t U := by
  intro i hi j hj; have hij := hg i hi j hj; refine ⟨hij.1,?_⟩
  by_cases H : (x j-x i).natAbs<d
  · exact (hprev _ H).mp hij.2
  have bi := bounds i; have bj := bounds j
  have hlr : l∈U ∧ r∈U := by
    have hxy := hij.1
    have two : (i=l ∧ j=r) ∨ (i=r ∧ j=l) := by
      by_cases h : x i ≤ x j
      · left; constructor <;> apply pt_ext <;> omega
      · right; constructor <;> apply pt_ext <;> omega
    rcases two with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have rest : ∃ k∈U, k≠l ∧ k≠r := by
    by_contra! hn; apply hu; ext k; simp only [Finset.mem_insert,Finset.mem_singleton]; constructor
    · exact fun h => or_iff_not_imp_left.mpr fun e => hn k h e
    · rintro (rfl|rfl) <;> tauto
  obtain ⟨k,hk,hkl,hkr⟩ := rest; have bk := bounds k
  obtain ⟨e1,ha⟩ := hg l hlr.1 k hk
  obtain ⟨e2,hb⟩ := hg k hk r hlr.2
  have hk0 : 0<x k := by by_contra! h; apply hkl; apply pt_ext <;> omega
  have hk1 : x k<d := by by_contra! h; apply hkr; apply pt_ext <;> omega
  have hA := (hprev _ (by omega : (x k-x l).natAbs<d)).mp ha
  have hB := (hprev _ (by omega : (x r-x k).natAbs<d)).mp hb
  convert sh_add hA hB using 1 <;> omega
lemma geo_iff {n d} (s : P n) (hs : Up s) (hd : d<n) (U : Finset (Mark n (n+d))) : good s U ↔ geom s U := by
  have H (i j : Mark n (n+d)) : (x j-x i).natAbs<n := by have := j.1.prop; have := i.1.prop; simp only [x] at *; omega
  simp only [good,geom,fits_r,small_r hs _ _ (H _ _)]
lemma find_diff {n d} (hd : 0<d) (hdn : d<n) {s t : P n} (us : Up s) (ut : Up t) (hprev : ∀ k<d, Sh s k ↔ Sh t k) (hs : Sh s d) (ht : ¬Sh t d) : avoidanceCount s≠avoidanceCount t := by
  classical
  let a : I n (n+d) := ⟨⟨0,by omega⟩,by dsimp; omega⟩
  let b : I n (n+d) := ⟨⟨d,by omega⟩,by dsimp; omega⟩
  let l : Mark n (n+d) := (a,a); let r : Mark n (n+d) := (b,b)
  have hl : x l=0 ∧ y l=0 := ⟨rfl,rfl⟩; have hr : x r=d ∧ y r=d := ⟨rfl,rfl⟩
  let E : Finset (Mark n (n+d)) := {l,r}
  have g (v : P n) : geom v E ↔ Sh v d := by
    constructor
    · intro h; have H := (h l (by simp [E]) r (by simp [E])).2; simpa [hl.1,hr.1] using H
    · intro h i hi j hj; simp only [E,Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [hl.1,hl.2,hr.1,hr.2,sh0,h]
  have eq (U) (h : U≠E) : term s U=term t U := by
    apply terms; rw [geo_iff _ us hdn,geo_iff _ ut hdn]; exact ⟨isolated hprev hl hr h,isolated (fun k hk => (hprev k hk).symm) hl hr h⟩
  have hT : term t E=0 := not_ne_iff.mp (fun h => ht ((g t).mp ((geo_iff _ ut hdn E).mp ((nonzero _ _).mp h))))
  have hS : term s E≠0 := (nonzero _ _).mpr ((geo_iff _ us hdn E).mpr ((g s).mpr hs))
  intro he
  have H := congrArg (fun f : ℕ → ℕ => (f (n+d) : ℤ)) he
  change (avoidanceCount s (n+d) : ℤ)=avoidanceCount t (n+d) at H
  have hn : 0<n := by omega
  rw [avoid_ie hn,avoid_ie hn,←Finset.sum_erase_add _ (term s) (Finset.mem_univ E),←Finset.sum_erase_add _ (term t) (Finset.mem_univ E)] at H
  have hh : ∑ U ∈ Finset.univ.erase E, term s U = ∑ U ∈ Finset.univ.erase E, term t U := Finset.sum_congr rfl (fun U h => eq U (Finset.mem_erase.mp h).1)
  rw [hh,hT] at H; exact hS (add_left_cancel H)
lemma classify {n} (hn : 0<n) {s t : P n} (hs : Up s) (ht : Up t) : avoidanceCount s=avoidanceCount t ↔ ∀ d<n, Sh s d ↔ Sh t d := by
  classical
  constructor
  · intro h; by_contra! hh
    have H : ∃ d, d<n ∧ ¬(Sh s d ↔ Sh t d) := by push_neg; exact hh
    let d := Nat.find H; have e : d<n ∧ ¬(Sh s d ↔ Sh t d) := Nat.find_spec H
    have hd : 0<d := by
      by_cases hz : d=0
      · have h0 (r : P n) : Sh r d := hz ▸ sh0 r
        exact (e.2 (iff_of_true (h0 s) (h0 t))).elim
      · omega
    have prev (k) (hk : k<d) : Sh s k ↔ Sh t k := by by_contra h'; exact Nat.find_min H hk ⟨by omega,h'⟩
    by_cases h1 : Sh s d <;> by_cases h2 : Sh t d
    · tauto
    · exact find_diff hd e.1 hs ht prev h1 h2 h
    · exact find_diff hd e.1 ht hs (fun k hk => (prev k hk).symm) h2 h1 h.symm
    · tauto
  · intro h; funext m
    suffices hh : (avoidanceCount s m : ℤ) = avoidanceCount t m by exact_mod_cast hh
    rw [avoid_ie hn,avoid_ie hn]; apply Finset.sum_congr rfl; intro U _; apply terms
    unfold good; apply forall_congr'; intro i; apply forall_congr'; intro _; apply forall_congr'; intro j; apply forall_congr'; intro _
    rw [fits_r,fits_r]; by_cases he : (x j-x i).natAbs<n
    · rw [small_r hs _ _ he,small_r ht _ _ he,h _ he]
    · rw [large_r s _ _ (by omega),large_r t _ _ (by omega)]

variable {α : Type} {w : ℕ → α} {n p q b : ℕ}
def Per (w : ℕ → α) (n p : ℕ) := ∀ i, i+p<n → w i=w (i+p)
def L (w : ℕ → α) (n : ℕ) := List.ofFn (fun i : Fin n => w i.val)
def Sym (u : ℕ → Bool) (n : ℕ) := ∀ i j, i+j+1=n → u i=u j
lemma perL : Per w n p ↔ (L w n).HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?]; simp only [L,List.length_ofFn]; constructor
  · intro h i hi; have h1 : i<n := by omega
    have h2 : i+p<n := by omega
    simp [h1,h2,h i h2]
  · intro h i hi; have h1 : i<n := by omega
    simpa [List.getElem?_ofFn,h1,hi] using h i (by omega)
lemma per_gcd (hp : Per w n p) (hq : Per w n q) (hl : p+q-Nat.gcd p q ≤ n) : Per w n (Nat.gcd p q) :=
  perL.mpr ((perL.mp hp).gcd (perL.mp hq) (by simpa [L] using hl))
lemma per_mod (hp : Per w n p) {i : ℕ} (hi : i<n) : w (i%p)=w i := by
  have h := List.HasPeriod.getElem?_mod p i (L w n) (perL.mp hp) (by simpa [L] using hi)
  have hm : i%p<n := lt_of_le_of_lt (Nat.mod_le _ _) hi
  simpa [L,List.getElem?_ofFn,hi,hm] using h

def pad (u : ℕ → Bool) (b : ℕ) (c : Bool) (i : ℕ) := if i<b then u i else c
def prim (v : ℕ → Bool) (p : ℕ) := ∀ d, 0<d → d<p → d∣p → ¬Per v p d
lemma half {d : ℕ} (hd : d<p) (dvd : d∣p) : 2*d ≤ p := by
  obtain ⟨k,rfl⟩ := dvd; cases k with
  | zero => omega
  | succ k => cases k with
    | zero => simp at hd
    | succ k => simp only [Nat.mul_succ]; omega
lemma rem_sub {r b d : ℕ} (hd : d ≤ b) (hr : r∣d) : (b-d)%r=b%r := by
  have eq := Nat.add_mod (b-d) d r
  simpa only [Nat.sub_add_cancel hd,Nat.mod_eq_zero_of_dvd hr,Nat.add_zero,Nat.mod_mod] using eq.symm
lemma mixed (u : ℕ → Bool) (hb : 0<b) (hlt : b<p) {a c : Bool} (hn : a≠c) {d e : ℕ} (hd : 0<d) (he : d ≤ e) (het : e<p) (hdv : d∣p) (hev : e∣p) (hdp : Per (pad u b a) p d) (hep : Per (pad u b c) p e) : False := by
  have hD := half (show d<p by omega) hdv; have hE := half het hev
  by_cases hbe : b<e
  · have h1 := per_mod hdp (i := p-d) (by omega); have h2 := per_mod hep (i := p-e) (by omega)
    rw [rem_sub (by omega) (dvd_refl d),Nat.mod_eq_zero_of_dvd hdv] at h1
    rw [rem_sub (by omega) (dvd_refl e),Nat.mod_eq_zero_of_dvd hev] at h2
    simp [pad,hb,show ¬p-d<b by omega,show ¬p-e<b by omega] at h1 h2
    exact hn (h1.symm.trans h2)
  have x : u (b-d)=a := by
    have h := hdp (b-d) (by omega)
    simpa [pad,show b-d<b by omega,Nat.sub_add_cancel (show d ≤ b by omega)] using h
  by_cases hg : b-d+e<p
  · have h := hep (b-d) hg; simp [pad,show b-d<b by omega,show ¬b-d+e<b by omega] at h
    exact hn (x.symm.trans h)
  have pref (k : ℕ) (c : Bool) (h : Per (pad u b c) p k) : Per u b k := by
    intro i hi; simpa [pad,hi,show i<b by omega] using h i (by omega)
  let r := Nat.gcd d e
  have hr : Per u b r := per_gcd (pref d a hdp) (pref e c hep) (by omega)
  have h1 := per_mod hr (i := b-d) (by omega); have h2 := per_mod hr (i := b-e) (by omega)
  rw [rem_sub (by omega) (Nat.gcd_dvd_left d e)] at h1
  rw [rem_sub (by omega) (Nat.gcd_dvd_right d e)] at h2
  have h := hep (b-e) (by omega)
  simp [pad,show b-e<b by omega,Nat.sub_add_cancel (show e ≤ b by omega)] at h
  exact hn (x.symm.trans (h1.symm.trans (h2.trans h)))
lemma filler (u : ℕ → Bool) (hb : 0<b) (hlt : b<p) : ∃ c, prim (pad u b c) p := by
  classical
  by_contra! hh
  obtain ⟨d,hd,hdt,hdv,hdp⟩ : ∃ d, 0<d ∧ d<p ∧ d∣p ∧ Per (pad u b false) p d := by simpa [prim] using hh false
  obtain ⟨e,he,het,hev,hep⟩ : ∃ e, 0<e ∧ e<p ∧ e∣p ∧ Per (pad u b true) p e := by simpa [prim] using hh true
  rcases le_total d e with h|h
  · exact mixed u hb hlt (by decide : false≠true) hd h het hdv hev hdp hep
  · exact mixed u hb hlt (by decide : true≠false) he h hdt hev hdv hep hdp
lemma shrink {a} (h : Per w n p) (hl : a ≤ n) : Per w a p := fun i hi => h i (by omega)
lemma transfer {v : ℕ → α} (e : ∀ i<n, w i=v i) : Per w n p ↔ Per v n p := by
  unfold Per; constructor <;> intro h i hi <;> specialize h i hi
  · rwa [e i (by omega),e (i+p) hi] at h
  · rwa [e i (by omega),e (i+p) hi]
lemma per_long (hp : Per w (b+p) p) : Per w (b+p) (p+q) ↔ Per w b q := by
  constructor
  · intro h i hi; have h1 := h i (by omega); have h2 := hp (i+q) (by omega)
    rwa [show i+(p+q)=i+q+p by omega,←h2] at h1
  · intro h i hi; have h1 := h i (by omega); have h2 := hp (i+q) (by omega)
    rwa [show i+(p+q)=i+q+p by omega,←h2]
lemma per_small (hpos : 0<p) (hp : Per w n p) (h : Per w p q) (hd : q∣p) : Per w n q := by
  intro i hi; have e1 := per_mod hp (show i<n by omega); have e2 := per_mod hp hi
  have e3 := per_mod h (Nat.mod_lt i hpos); have e4 := per_mod h (Nat.mod_lt (i+q) hpos)
  rw [Nat.mod_mod_of_dvd i hd] at e3; rw [Nat.mod_mod_of_dvd (i+q) hd,Nat.add_mod_right] at e4
  exact e1.symm.trans (e3.symm.trans (e4.trans e2))
lemma nongap {h u : ℕ → Bool} {c : Bool} (hb : 0<b) (hp : b<p) (hq : 0<q) (hlt : q<p) (e : ∀ i<p, h i=pad u b c i) (h1 : Per h (b+p) p) (h2 : Per h (b+p) q) (h3 : prim (pad u b c) p) : False := by
  by_cases hq' : q ≤ b
  · have hg := per_gcd h1 h2 (by omega)
    exact h3 _ (Nat.gcd_pos_of_pos_left _ (by omega)) (lt_of_le_of_lt (Nat.gcd_le_right _ hq) hlt) (Nat.gcd_dvd_left _ _) ((transfer e).mp (shrink hg (by omega)))
  have allc (i) (hi : i<p) : h i=c := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i<b
      · rw [h2 i (by omega)]; by_cases H : i+q<p
        · rw [e _ H]; simp [pad,show ¬i+q<b by omega]
        · have eq := h1 (i+q-p) (by omega); rw [show i+q-p+p=i+q by omega] at eq
          exact eq.symm.trans (ih _ (by omega) (by omega))
      · rw [e _ hi]; simp [pad,h]
  apply h3 1 (by omega) (by omega) (one_dvd _); apply (transfer e).mp
  exact fun i hi => (allc i (by omega)).trans (allc _ hi).symm
lemma sym_realize (w : ℕ → α) (n : ℕ) (hend : w 0=w (n-1)) : ∃ h, Sym h n ∧ ∀ q, Per w n q ↔ Per h n q := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · refine ⟨fun _ => false,fun _ _ _ => rfl,fun q => ⟨fun _ _ _ => rfl,fun _ i hi => ?_⟩⟩; rw [show i+q=i by omega]
    have H : ∃ p, 0<p ∧ p<n ∧ Per w n p := by
      refine ⟨n-1,by omega,by omega,fun i hi => ?_⟩; have hz : i=0 := by omega
      simpa [hz] using hend
    let p := Nat.find H; obtain ⟨hp,plt,hP⟩ := Nat.find_spec H
    change 0<p at hp; change p<n at plt; change Per w n p at hP
    let b := n-p; have hb : 0<b := by dsimp [b]; omega
    have hn : n=b+p := by dsimp [b]; omega
    have hP' : Per w (b+p) p := hn ▸ hP
    have minimal (q) (hq : 0<q) (hl : q<p) (hh : Per w n q) : False := (Nat.find_min H hl) ⟨hq,by omega,hh⟩
    have e := hP (b-1) (by omega); rw [show b-1+p=n-1 by omega] at e
    obtain ⟨u,hu,heq⟩ := ih b (by omega) (hend.trans e.symm)
    obtain ⟨c,hc⟩ : ∃ c, b<p → prim (pad u b c) p := by
      by_cases h : b<p
      · obtain ⟨c,hc⟩ := filler u hb h; exact ⟨c,fun _ => hc⟩
      · exact ⟨false,fun hh => (h hh).elim⟩
    let f (i : ℕ) := pad u b c (i%p)
    have bef (i) (hi : i<p) : f i=pad u b c i := by simp [f,Nat.mod_eq_of_lt hi]
    have pref (i) (hi : i<b) : f i=u i := by
      have hmod := per_mod ((heq p).mp (shrink hP (by omega))) hi
      simpa [f,pad,lt_of_le_of_lt (Nat.mod_le i p) hi] using hmod
    have cyc (i) : f (i+p)=f i := by simp [f]
    have hFp : Per f (b+p) p := fun i _ => (cyc i).symm
    refine ⟨f,?_,?_⟩
    · intro i j hij
      have side (a z : ℕ) (ha : a<b) (hh : a+z+1=n) : f a=f z := by
        have ez : z=(b-1-a)+p := by omega
        rw [ez,cyc,pref _ ha,pref _ (by omega)]; exact hu _ _ (by omega)
      by_cases hi : i<b
      · exact side i j hi hij
      by_cases hj : j<b
      · exact (side j i hj (by omega)).symm
      rw [bef _ (by omega),bef _ (by omega)]; simp [pad,hi,hj]
    · intro q; by_cases hq : p ≤ q
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
        rw [hn,per_long hP',per_long hFp,heq]; exact (transfer pref).symm
      by_cases h0 : q=0
      · subst q; simp [Per]
      have hq0 : 0<q := by omega
      refine ⟨fun hh => (minimal q hq0 (by omega) hh).elim,fun hh => False.elim ?_⟩
      rw [hn] at hh; by_cases hbp : b<p
      · exact nongap hb hbp hq0 (by omega) bef hFp hh (hc hbp)
      have hg := per_gcd hFp hh (by omega)
      have h' := (heq _).mpr ((transfer pref).mp (shrink hg (by omega)))
      exact minimal _ (Nat.gcd_pos_of_pos_left _ hp) (lt_of_le_of_lt (Nat.gcd_le_right _ hq0) (by omega)) (per_small hp hP (shrink h' (by omega)) (Nat.gcd_dvd_left _ _))

def dx {n} (s : P n) (i : ℕ) : ℤ := if h : i<n then ((s ⟨i,h⟩).val : ℤ)-i else 0
def height {n} (s : P n) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, dx s i
lemma height_succ {n} (s : P n) (k : ℕ) : height s (k+1)=height s k+dx s k := Finset.sum_range_succ _ _
lemma cut_zero {n k} (hk : k ≤ n) (s : P n) (h : ∀ i : Fin n, (s i).val<k ↔ i.val<k) : height s k=0 := by
  have H (i : Fin k) : i.val<n := by have := i.isLt; omega
  let f (i : Fin k) : Fin k := ⟨(s ⟨i.val,H i⟩).val,(h _).2 i.isLt⟩
  have hf : Function.Injective f := by
    intro i j he
    have hh : (⟨i.val,H i⟩ : Fin n)=⟨j.val,H j⟩ := s.injective (Fin.ext (congrArg (fun z : Fin k => z.val) he))
    exact Fin.ext (congrArg (fun z : Fin n => z.val) hh)
  let e : P k := Equiv.ofBijective f hf.bijective_of_finite
  have he := Equiv.sum_comp e (fun i : Fin k => (i.val : ℤ)); unfold height; rw [← Fin.sum_univ_eq_sum_range]
  simp only [dx,dif_pos (H _),Finset.sum_sub_distrib,sub_eq_zero]; exact he
lemma height_period {n d} (hd : d ≤ n) (s : P n) : Sh s d ↔ ∀ i, d+i ≤ n → height s (d+i)=height s i := by
  constructor
  · intro h
    have step (i) (hi : d+i ≤ n) : height s (d+i)=height s i+height s d := by
      induction i with
      | zero => simp [height]
      | succ i ih =>
        have he := h ⟨i,by omega⟩ ⟨d+i,by omega⟩ (Nat.add_comm _ _)
        rw [←Nat.add_assoc,height_succ,height_succ,ih (by omega)]
        simp only [dx,dif_pos (show d+i<n by omega),dif_pos (show i<n by omega)]; omega
    have hp := cut_zero (show n-d ≤ n by omega) s (preserves_cut h)
    have ht := cut_zero (le_refl n) s (fun _ => iff_of_true (Fin.isLt _) (Fin.isLt _))
    have hl := step (n-d) (by omega); rw [Nat.add_sub_of_le hd,ht,hp,zero_add] at hl
    intro i hi; simpa [←hl] using step i hi
  · intro H i j hj; have hi := i.isLt; have hJ := j.isLt
    have h1 := H i.val (by omega); have h2 := H (i.val+1) (by omega)
    have hj' : j.val=d+i.val := by omega
    rw [← Nat.add_assoc,←hj',height_succ,height_succ] at h2; rw [←hj'] at h1
    simp only [dx,dif_pos hi,dif_pos hJ] at h2
    change height s j.val+((s j).val-j.val : ℤ)=height s i.val+((s i).val-i.val : ℤ) at h2; omega
lemma to_pal {n} (s : P n) : ∃ u, Sym u (n+1) ∧ ∀ d ≤ n, Sh s d ↔ Per u (n+1) d := by
  have ht := cut_zero (le_refl n) s (fun _ => iff_of_true (Fin.isLt _) (Fin.isLt _))
  have hend : height s 0=height s (n+1-1) := by rw [Nat.add_sub_cancel,ht]; simp [height]
  obtain ⟨u,hu,he⟩ := sym_realize (height s) (n+1) hend
  refine ⟨u,hu,fun d hd => ?_⟩; rw [←he,height_period hd]; unfold Per; apply forall_congr'; intro i
  rw [Nat.add_comm d,Nat.lt_succ_iff,eq_comm]

def anchor (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if w (k+1) then anchor w k else k+1
lemma anchor_le (w : ℕ → Bool) (i : ℕ) : anchor w i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [anchor]; split <;> omega
lemma anchor_mono (w : ℕ → Bool) : Monotone (anchor w) := by
  apply monotone_nat_of_le_succ; intro i; simp only [anchor]; split <;> have := anchor_le w i <;> omega
lemma anchor_cut {w : ℕ → Bool} (h0 : w 0=false) (i : ℕ) : w (anchor w i)=false := by
  induction i with
  | zero => exact h0
  | succ i ih => by_cases h : w (i+1) <;> simp_all [anchor]
lemma anchor_eq {w : ℕ → Bool} (h0 : w 0=false) (i : ℕ) : anchor w i=i ↔ w i=false := by
  cases i with
  | zero => simp [anchor,h0]
  | succ i => have := anchor_le w i; by_cases h : w (i+1) <;> simp_all [anchor] <;> omega

def move (w : ℕ → Bool) (i : ℕ) := if w (i+1) then i+1 else anchor w i
lemma move_bound {w : ℕ → Bool} {n i : ℕ} (hn : w n=false) (hi : i<n) : move w i<n := by
  simp only [move]; split
  · rename_i h; by_contra! h'; have he : i+1=n := by omega
    simp_all
  · have := anchor_le w i; omega
lemma move_inj {w : ℕ → Bool} (h0 : w 0=false) : Function.Injective (move w) := by
  intro i j eq
  have hx (i j : ℕ) (h : w (i+1)=false) (e : anchor w i=anchor w j) : j ≤ i := by
    by_contra! hj; have hh := anchor_mono w (show i+1 ≤ j by omega)
    have hi := (anchor_eq h0 (i+1)).mpr h; have := anchor_le w i; omega
  by_cases hi : w (i+1) <;> by_cases hj : w (j+1) <;> simp_all only [move,if_true]
  · omega
  · have := anchor_cut h0 j; simp_all
  · have := anchor_cut h0 i; simp_all
  · exact le_antisymm (hx j i (by simpa using hj) eq.symm) (hx i j (by simpa using hi) eq)
lemma realize_directed {w : ℕ → Bool} {n} (h0 : w 0=false) (hn : w n=false) : ∃ s : P n, ∀ d ≤ n, Sh s d ↔ Per w (n+1) d := by
  let f (i : Fin n) : Fin n := ⟨move w i.val,move_bound hn i.isLt⟩
  have hf : Function.Injective f := by intro i j e; exact Fin.ext (move_inj h0 (congrArg Fin.val e))
  let s : P n := Equiv.ofBijective f hf.bijective_of_finite
  refine ⟨s,fun d hd => ?_⟩
  have ee : Per w (n+1) d ↔ ∀ i, d+i ≤ n → w (d+i)=w i := by
    unfold Per; apply forall_congr'; intro i; rw [Nat.add_comm d,Nat.lt_succ_iff,eq_comm]
  rw [ee]; constructor
  · intro hs
    have pres (i : Fin n) : (s i).val<d ↔ i.val<d := by
      have hr (j : Fin n) (hj : d ≤ j.val) : d ≤ (s j).val := by
        let i : Fin n := ⟨j.val-d,by have := j.isLt; omega⟩
        have he := hs i j (by dsimp [i]; omega); omega
      refine ⟨fun h => ?_,fun h => ?_⟩
      · by_contra! hh; have := hr i hh; omega
      · by_contra! hh
        have h' := Equiv.Perm.perm_symm_on_of_perm_on_finite (f := s) (p := fun k : Fin n => d ≤ k.val) hr hh
        simp at h'; omega
    intro i hi; cases i with
    | zero =>
      simp only [Nat.add_zero]; by_cases hd0 : d=0
      · simp [hd0]
      · let j : Fin n := ⟨d-1,by omega⟩
        have h := (pres j).2 (by dsimp [j]; omega); change move w (d-1)<d at h
        simp only [move,show d-1+1=d by omega] at h; split at h
        · omega
        · simp_all
    | succ i =>
      let k : Fin n := ⟨i,by omega⟩; let j : Fin n := ⟨d+i,by omega⟩
      have he := hs k j (Nat.add_comm _ _); change move w (d+i)=move w i+d at he
      rw [←Nat.add_assoc]
      by_cases h : w (i+1) <;> by_cases h' : w (d+i+1) <;> simp_all [move] <;> have := anchor_le w (d+i) <;> have := anchor_le w i <;> omega
  · intro hp i j hj
    have ha (k : ℕ) (hk : d+k ≤ n) : anchor w (d+k)=d+anchor w k := by
      induction k with
      | zero => have h := hp 0 (by omega); simp only [Nat.add_zero,h0] at h; simpa [anchor] using (anchor_eq h0 d).mpr h
      | succ k ih =>
        rw [←Nat.add_assoc,anchor,anchor]; have eq := hp (k+1) hk; rw [←Nat.add_assoc] at eq
        rw [eq]; split <;> simp [ih (by omega),Nat.add_assoc]
    have hi := i.isLt; have hJ := j.isLt
    change move w j.val=move w i.val+d
    rw [show j.val=d+i.val by omega,Nat.add_comm (move w i.val) d]; simp only [move]
    have h := hp (i.val+1) (by omega); rw [←Nat.add_assoc] at h
    rw [h]; split <;> simp [ha i.val (by omega),Nat.add_assoc]
lemma normalize_sh {n} (hn : 3 ≤ n) (s : P n) : ∃ t : P n, Up t ∧ ∀ d, Sh s d ↔ Sh t d := by
  by_cases H : Up s
  · exact ⟨s,H,fun _ => Iff.rfl⟩
  let z : Fin n := ⟨0,by omega⟩; let a : Fin n := ⟨1,by omega⟩
  let t := Equiv.swap z a
  have ht : t z=a := Equiv.swap_apply_left _ _; have ht' : t a=z := Equiv.swap_apply_right _ _
  have hz : z.val=0 := rfl; have ha : a.val=1 := rfl
  refine ⟨t,?_,fun d => ?_⟩
  · intro i j hi hj
    rw [show i=z from Fin.ext (by omega),ht,Equiv.swap_apply_of_ne_of_ne (by intro e; subst j; omega : j≠z) (by intro e; subst j; omega : j≠a)]; omega
  · by_cases hd : d=0
    · subst d; exact iff_of_true (sh0 s) (sh0 t)
    by_cases hg : n ≤ d
    · exact iff_of_true (shge s hg) (shge t hg)
    refine iff_of_false (fun h => H (fun i j hi hj => (sh_order (by omega) (by omega) h hi hj).le)) ?_
    intro h; let k : Fin n := ⟨d,by omega⟩; have hk : k.val=d := rfl
    have he := h z k (by omega); rw [ht] at he; by_cases ee : k=a
    · rw [ee,ht'] at he; omega
    · have hh : t k=k := Equiv.swap_apply_of_ne_of_ne (by intro e; rw [e] at hk; omega) ee
      rw [hh] at he; omega

lemma symL (u : ℕ → Bool) (n : ℕ) : (L u n).Palindrome ↔ Sym u n := by
  rw [List.Palindrome.iff_reverse_eq]; constructor
  · intro h i j he; have hi : i<(L u n).length := by simp [L]; omega
    have e := congrArg (fun l : List Bool => l[i]?) h
    simp [List.getElem?_reverse,hi,L,List.getElem?_ofFn,show i<n by omega,show n-1-i=j by omega,show j<n by omega] at e; exact e.symm
  · intro h; apply List.ext_getElem (by simp); intro i hi _; simp only [List.getElem_reverse,List.length_ofFn,L,List.getElem_ofFn]; apply h; simp [L] at hi; omega
lemma takeL (u : ℕ → Bool) {k n : ℕ} (hk : k ≤ n) : (L u n).take k=L u k := by
  apply List.ext_getElem (by simp [L,hk]); intro i hi hj; simp [L]
lemma prefL (u : ℕ → Bool) {n} (hu : Sym u n) (k : ℕ) : k∈palindromePrefixLengths (L u n) ↔ 1 ≤ k ∧ k ≤ n ∧ Per u n (n-k) := by
  classical
  simp only [palindromePrefixLengths,Finset.mem_filter,Finset.mem_Icc,L,List.length_ofFn]
  change (_ ∧ ((L u n).take k).Palindrome) ↔ _; by_cases hk : k ≤ n
  · rw [takeL u hk,symL]
    have he : Sym u k ↔ Per u n (n-k) := by
      constructor
      · intro h i hi; exact (h i (k-1-i) (by omega)).trans (hu _ _ (by omega))
      · intro h i j he; exact (h i (by omega)).trans (hu _ _ (by omega))
    tauto
  · tauto
instance {n} (s : P n) (d : ℕ) : Decidable (Sh s d) := by unfold Sh; infer_instance
def sig {n} (s : P n) : Finset ℕ := (Finset.Icc 1 (n+1)).filter (fun k => Sh s (n+1-k))
abbrev U (n : ℕ) := {s : P n // Up s}
def code {n} (s : U n) := sig s.val
lemma sig_eq {n} (s t : P n) : sig s=sig t ↔ ∀ d<n, Sh s d ↔ Sh t d := by
  classical
  constructor
  · intro e d hd; have h := Finset.ext_iff.mp e (n+1-d)
    simpa [sig,show 1 ≤ n+1-d by omega,show n+1-(n+1-d)=d by omega] using h
  · intro h; ext k; simp only [sig,Finset.mem_filter,Finset.mem_Icc]; by_cases hk : 1 ≤ k ∧ k ≤ n+1
    · by_cases hd : n+1-k<n
      · rw [h _ hd]
      · rw [show n+1-k=n by omega]; simp [shge]
    · simp [hk]
lemma left_count {n} (hn : 3 ≤ n) : a304178 (n+1)=Nat.card (Set.range (@code n)) := by
  classical
  unfold a304178; rw [Nat.card_coe_set_eq]; convert (Set.ncard_coe_finset _).symm using 2; ext z; symm
  simp only [Finset.mem_coe,Set.mem_range,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]; constructor
  · rintro ⟨g,hg,rfl⟩
    let w (i : ℕ) : Bool := if hi : i<n+1 then g ⟨i,hi⟩ else false
    have e : L w (n+1)=List.ofFn g := by apply List.ext_getElem (by simp [L]); intro i hi hj; simp_all [L,w]
    rw [←e] at hg ⊢; have h := (symL _ _).mp hg
    let u (i : ℕ) := Bool.xor (w i) (w 0)
    have eu (i j) : u i=u j ↔ w i=w j := by cases hw : w 0 <;> simp [u,hw]
    have hu (d) : Per u (n+1) d ↔ Per w (n+1) d := by simp only [Per,eu]
    obtain ⟨r,hr⟩ := realize_directed (w := u) (by simp [u]) (n := n) (by have hh := h n 0 (by omega); simp [u,hh])
    obtain ⟨s,hs,he⟩ := normalize_sh hn r
    refine ⟨⟨s,hs⟩,?_⟩; ext k; simp only [code,sig,Finset.mem_filter,Finset.mem_Icc,prefL _ h]; by_cases hk : 1 ≤ k ∧ k ≤ n+1
    · rw [←he,hr _ (by omega),hu]; tauto
    · tauto
  · rintro ⟨s,rfl⟩; obtain ⟨u,hu,hp⟩ := to_pal s.val
    refine ⟨fun i => u i.val,(symL _ _).mpr hu,?_⟩; change palindromePrefixLengths (L u (n+1))=sig s.val
    ext k; simp only [sig,Finset.mem_filter,Finset.mem_Icc,prefL _ hu]; by_cases hk : 1 ≤ k ∧ k ≤ n+1
    · rw [hp _ (by omega)]; tauto
    · tauto
lemma right_count {n} (hn : 0<n) : Nat.card (Set.range (@code n))=Nat.card (Quotient (wilfSetoid n)) := by
  let av := fun s : U n => avoidanceCount s.val
  rw [wilfSetoid,Nat.card_congr (Setoid.quotientKerEquivRange _)]
  have eq : Set.range (@avoidanceCount n)=Set.range av := by
    ext f; constructor
    · rintro ⟨s,rfl⟩; by_cases hs : Up s
      · exact ⟨⟨s,hs⟩,rfl⟩
      · exact ⟨⟨flip s,up_flip hs⟩,(flip_av s).symm⟩
    · rintro ⟨s,rfl⟩; exact ⟨s.val,rfl⟩
  rw [eq,←Nat.card_congr (Setoid.quotientKerEquivRange av),←Nat.card_congr (Setoid.quotientKerEquivRange (@code n))]
  have hk : Setoid.ker (@code n)=Setoid.ker av := by
    ext s t; exact (sig_eq _ _).trans (classify hn s.prop t.prop).symm
  rw [hk]
end Profiles304178

theorem OMA.solution : type_of% @OMA.S_oeis_a304178.main := by
  intro n hn
  exact (Profiles304178.left_count hn).trans (Profiles304178.right_count (by omega))
