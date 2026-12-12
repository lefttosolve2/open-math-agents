import OMAStatements.S_mo_335178
import Mathlib

/-!
# A reduction from coincidence of extension counts

The two end charts are related to the ambient coordinates by rational
Householder reflections. Small corners lie inside the order constraints
and force the far cone to be redundant. Order chambers are sorted, with
ties broken by the natural labeling. The map exchanging ends permutes
coordinates and reflects the height, so chamber products really match
by rigid motions.

For separation, choose the dimension to make the equal-intercept corner
have rational ridge weights and an irrational angle in units of π.
Niven's theorem applies to the double angle. In the other corner the two
weights involve square roots of integers which reduce to nonsquares 2
and 6 modulo 11. Their rational span misses 1. Duality now gives two
rational-linear probes detecting the former corner alone.
-/

namespace CornerTags
open Real
noncomputable section

lemma not_sq₁ (k : ℕ) : Irrational (√((17*(242*k^2+330*k+113)-16 : ℕ):ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨x,hx⟩
  have e : ((17*(242*k^2+330*k+113)-16 : ℕ) : ZMod 11) = (x:ZMod 11)*x := by
    rw [hx,Nat.cast_mul]
  rw [Nat.cast_sub (by omega : 16 ≤ 17*(242*k^2+330*k+113))] at e
  push_cast at e
  rw [show (242:ZMod 11)=0 from by decide,show (330:ZMod 11)=0 from by decide,zero_mul,zero_mul,zero_add,zero_add] at e
  exact (by decide : ∀ a : ZMod 11, (17*113-16:ZMod 11) ≠ a*a) x e

lemma not_sq₂ (k : ℕ) : Irrational (√((17*(242*k^2+330*k+113)-1 : ℕ):ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨x,hx⟩
  have e : ((17*(242*k^2+330*k+113)-1 : ℕ) : ZMod 11) = (x:ZMod 11)*x := by
    rw [hx,Nat.cast_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ 17*(242*k^2+330*k+113))] at e
  push_cast at e
  rw [show (242:ZMod 11)=0 from by decide,show (330:ZMod 11)=0 from by decide,zero_mul,zero_mul,zero_add,zero_add] at e
  exact (by decide : ∀ a : ZMod 11, (17*113-1:ZMod 11) ≠ a*a) x e

lemma two_radicals (a b : ℕ) (ha : Irrational (√(a:ℝ))) (hb : Irrational (√(b:ℝ))) :
    (1:ℝ) ∉ Submodule.span ℚ {√(a:ℝ),√(b:ℝ)} := by
  intro h
  obtain ⟨x,y,t⟩ := Submodule.mem_span_pair.mp h
  rw [Rat.smul_def,Rat.smul_def] at t
  by_cases z : x=0
  · rw [z,Rat.cast_zero,zero_mul,zero_add] at t
    exact hb.ne_rat y⁻¹ (by rw [Rat.cast_inv];exact eq_inv_of_mul_eq_one_right t)
  apply ha.ne_rat ((1+x^2*(a:ℚ)-y^2*(b:ℚ))/(2*x))
  push_cast
  rw [eq_div_iff (by exact mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr z))]
  have q := congrArg (fun u : ℝ => u^2) (show (y:ℝ)*√b=1-x*√a by linarith)
  have ea : ((x:ℝ)*√a)^2 = x^2*(a:ℝ) := by rw [mul_pow,sq_sqrt (by positivity)]
  have eb : ((y:ℝ)*√b)^2 = y^2*(b:ℝ) := by rw [mul_pow,sq_sqrt (by positivity)]
  linarith

lemma awkward (m : ℕ) (hm : 8 ≤ m) :
    arccos (1/√((m:ℝ)+1)) ∉ Submodule.span ℚ {(π:ℝ)} := by
  intro h
  obtain ⟨q,e⟩ := Submodule.mem_span_singleton.mp h
  rw [Rat.smul_def] at e
  have u := sq_sqrt (show 0 ≤ (m:ℝ)+1 by positivity)
  have em : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (1:ℝ) ≤ √((m:ℝ)+1) := by nlinarith [sqrt_nonneg ((m:ℝ)+1)]
  let a := arccos (1/√((m:ℝ)+1))
  have c : cos (2*a) = 2/((m:ℝ)+1)-1 := by
    rw [cos_two_mul,show cos a=1/√((m:ℝ)+1) from
      cos_arccos (by linarith [show 0 ≤ 1/√((m:ℝ)+1) by positivity])
        ((div_le_one (by positivity)).mpr hp),div_pow,u]
    ring
  have hq := niven (θ:=2*a) ⟨2*q,by push_cast;unfold a;rw [←e];ring⟩
    ⟨2/((m:ℚ)+1)-1,by push_cast;exact c⟩
  have s : 2/((m:ℝ)+1) < 1/2 := by rw [div_lt_iff₀ (by positivity)];linarith
  have p : 0 < 2/((m:ℝ)+1) := by positivity
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with z|z|z|z|z <;> linarith

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178 Real
noncomputable section

lemma dim (k : ℕ) : side k^2+1 = 2*half k := by unfold side OMA.S_mo_335178.half;ring

lemma bySquare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x^2=y^2) : x=y := by nlinarith

lemma mass_zero (r : ℕ) (t : 113 ≤ r) (f g : Probe)
    (za : f (√((17*r-16:ℕ):ℝ)) = 0) (zb : f (√((17*r-1:ℕ):ℝ)) = 0) :
    tag r f g true = 0 := by
  let a := 17*r - 16
  let b := 17*r - 1
  have aa : 2*√(17*(r:ℝ)/4-2^2) = √(a:ℝ) := by
      apply bySquare
      · positivity
      · exact sqrt_nonneg _
      have h : (113:ℝ) ≤ r := by exact_mod_cast t
      rw [mul_pow,sq_sqrt (by linarith),sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [a]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  have bb : (1/2:ℝ)*√(17*(r:ℝ)/4-(1/2)^2) = (1/4:ℚ) • √(b:ℝ) := by
      rw [Rat.smul_def]
      rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      apply bySquare
      · positivity
      · exact mul_nonneg (by norm_num) (sqrt_nonneg _)
      have h : (113:ℝ) ≤ r := by exact_mod_cast t
      rw [mul_pow,sq_sqrt (by linarith),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [b]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  change f (√(a:ℝ)) = 0 at za
  change f (√(b:ℝ)) = 0 at zb
  simp only [tag,↓reduceIte,ridge,aa,bb,map_smul,za,zb,smul_zero,zero_mul,add_zero,mul_zero]

lemma separate (k : ℕ) :
    ∃ f g : Probe, g π = 0 ∧ tag (half k) f g true = 0 ∧ tag (half k) f g false ≠ 0 := by
  let a := 17*half k-16
  let b := 17*half k-1
  have t : 113 ≤ half k := by unfold OMA.S_mo_335178.half;omega
  have l : 8 ≤ side k^2 := by have v := dim k;omega
  obtain ⟨f,fo,fa⟩ := Submodule.exists_le_ker_of_notMem
    (two_radicals a b (not_sq₁ k) (not_sq₂ k))
  obtain ⟨g,go,ga⟩ := Submodule.exists_le_ker_of_notMem (awkward (side k^2) l)
  have za : f (√(a:ℝ)) = 0 := LinearMap.mem_ker.mp (fa (Submodule.subset_span (Or.inl rfl)))
  have zb : f (√(b:ℝ)) = 0 := LinearMap.mem_ker.mp (fa (Submodule.subset_span (Or.inr rfl)))
  refine ⟨f,g,LinearMap.mem_ker.mp (ga (Submodule.subset_span rfl)),?_,?_⟩
  · exact mass_zero (half k) t f g za zb
  · have ds : 2*(half k:ℝ) = ((side k^2:ℕ):ℝ)+1 := by exact_mod_cast (dim k).symm
    have r : (0:ℚ) < half k := by exact_mod_cast (show 0 < half k by omega)
    have s : 0 < side k := by unfold side;omega
    have z : f (√(((side k)^2:ℕ):ℝ)) ≠ 0 := by
      rw [Nat.cast_pow,sqrt_sq (by positivity)]
      have q : (side k:ℝ) = (side k:ℚ) • (1:ℝ) := by simp
      rw [q,map_smul,smul_eq_mul]
      exact mul_ne_zero (by positivity) fo
    simp only [tag,Bool.false_eq_true,↓reduceIte,ridge,ds,one_pow,
      add_sub_cancel_right,one_mul]
    exact mul_ne_zero (by positivity) (mul_ne_zero z go)

lemma cert {m : ℕ} (k : ℕ) (P Q : Relation m) : certificates P Q (half k) := by
  classical
  let _ : Finite (Exts P) := inferInstanceAs (Finite {e : Equiv.Perm (Fin m) // ∀ i j, P i j → e i < e j})
  let _ : Finite (Exts Q) := inferInstanceAs (Finite {e : Equiv.Perm (Fin m) // ∀ i j, Q i j → e i < e j})
  refine ⟨Finite.card_eq,?_,?_⟩
  · intro e f g _
    simp [reading,e,add_comm]
  intro h
  obtain ⟨f,g,w,z,p⟩ := separate k
  have v := h f g w
  simp [reading,z] at v
  exact (v.resolve_right p).symm

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178
noncomputable section
variable {m : ℕ}

lemma covers (P : Relation m) (hp : natural P) (x : V m) :
    order P x ↔ ∃ e : Exts P, chamber e x := by
  constructor
  · intro h
    let key := fun i => toLex (x i,i)
    let ρ := Tuple.sort key
    have cmp {i j : Fin m} (e : ρ.symm i ≤ ρ.symm j) :
        x i < x j ∨ x i = x j ∧ i ≤ j := by
      have u : key (ρ (ρ.symm i)) ≤ key (ρ (ρ.symm j)) := Tuple.monotone_sort key e
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at u
      exact Prod.Lex.toLex_le_toLex.mp u
    have ext (i j : Fin m) (p : P i j) : ρ.symm i < ρ.symm j := by
      by_contra! bad
      rcases cmp bad with lt|v
      · exact lt.not_ge (h.2 i j p)
      · exact (hp i j p).not_ge v.2
    refine ⟨⟨ρ.symm,ext⟩,fun i => h.1 (ρ i),?_⟩
    intro i j ij
    have u : ρ.symm (ρ i) ≤ ρ.symm (ρ j) := by simpa using ij
    exact (cmp u).elim (fun e => e.le) (fun e => e.1.le)
  · rintro ⟨e,box,mono⟩
    constructor
    · intro i
      simpa using box (e.val i)
    intro i j u
    simpa using mono (e.property i j u).le

lemma format {P : Relation m} (e : Exts P) (x y : V m) :
    ∑ i, ((x ∘ e.val.symm) i - (y ∘ e.val.symm) i)^2 = ∑ i, (x i-y i)^2 :=
  Equiv.sum_comp e.val.symm (fun i => (x i-y i)^2)

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178 Finset
noncomputable section
variable {m : ℕ}

def shift (z : EndSpace m) := 2*((∑ i, z.1 i)-z.2)/((m:ℝ)+1)
lemma rotate_def (z : EndSpace m) :
    rotate z = (fun i => z.1 i - shift z,z.2+shift z) := rfl

lemma shift_mul (z : EndSpace m) :
    shift z * ((m:ℝ)+1) = 2*((∑ i, z.1 i)-z.2) :=
  div_mul_cancel₀ _ (by positivity)

lemma shifts (z : EndSpace m) : shift (rotate z) = -shift z := by
  rw [rotate_def]
  change 2*((∑ i, (z.1 i - shift z))-(z.2+shift z))/((m:ℝ)+1) = _
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_eq_iff (by positivity)]
  linarith [shift_mul z]

lemma undo (z : EndSpace m) : rotate (rotate z) = z := by
  rw [rotate_def (rotate z),shifts,rotate_def z]
  simp

lemma iso (z : EndSpace m) : OMA.S_mo_335178.sq (rotate z) = OMA.S_mo_335178.sq z := by
  simp only [OMA.S_mo_335178.sq,rotate_def,sub_sq,sum_add_distrib,sum_sub_distrib,
    ←sum_mul,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination shift z * shift_mul z

lemma linear (x y : EndSpace m) : rotate (x-y) = rotate x - rotate y := by
  have c : shift (x-y) = shift x - shift y := by
    simp only [shift,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sum_sub_distrib]
    ring
  rw [rotate_def,c,rotate_def x,rotate_def y]
  ext i <;> simp <;> ring

lemma positive {z : EndSpace m} (p : orthant z) :
    0 ≤ ∑ i, z.1 i := sum_nonneg fun i _ => p.1 i

lemma away {z : EndSpace m} (U : Finset (Fin m)) (b : Bool)
    (hz : orthant z) (w : 4 ≤ width z) : 1 ≤ cut U b z := by
  cases b
  · exact le_trans (by norm_num) w
  · have a : 0 ≤ ∑ i ∈ U, z.1 i := sum_nonneg fun i _ => hz.1 i
    unfold width at w
    rw [←sum_add_sum_compl U] at w
    simp only [cut,↓reduceIte]
    linarith

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178 Finset
noncomputable section
variable {m : ℕ}

lemma bounds (i : Fin m) : 32 ≤ anchor i ∧ anchor i ≤ L m - 32 := by
  have q : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
  unfold anchor L
  constructor <;> linarith

lemma control {P : Relation m} (lab : natural P) {x : V m}
    (h : ∀ i, -12 ≤ x i - anchor i ∧ x i - anchor i ≤ 12) : order P x := by
  constructor
  · intro i
    constructor <;> linarith [bounds i,h i]
  intro i j e
  have u : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
    exact_mod_cast (show i.val < j.val from lab _ _ e)
  have v : anchor i + 32 ≤ anchor j := by unfold anchor;linarith
  linarith [h i,h j]

lemma near_tip (hm : 2 ≤ m) {z : EndSpace m}
    (h : orthant z) (w : width z ≤ 4) :
    (∀ i, -12 ≤ (rotate z).1 i ∧ (rotate z).1 i ≤ 12) ∧
    0 ≤ (rotate z).2 ∧ (rotate z).2 ≤ 12 := by
  have e : (2:ℝ) ≤ m := by exact_mod_cast hm
  have a := positive h
  have b := h.2
  unfold width at w
  have p : 0 < (m:ℝ)+1 := by positivity
  have sn := shift_mul z
  have low : -8 ≤ shift z := by
    apply le_of_mul_le_mul_right _ p
    linarith
  have high : shift z ≤ 8 := by
    apply le_of_mul_le_mul_right _ p
    linarith
  rw [rotate_def]
  dsimp only
  refine ⟨?_,?_,by linarith⟩
  · intro i
    have v : z.1 i ≤ ∑ j, z.1 j := single_le_sum (fun j _ => h.1 j) (mem_univ i)
    constructor <;> linarith [h.1 i]
  apply nonneg_of_mul_nonneg_left _ p
  nlinarith

lemma close (hm : 2 ≤ m) {P : Relation m} (lab : natural P) {x : V m} {s : ℝ}
    (h : orthant (rotate (x-anchor,s))) (w : width (rotate (x-anchor,s)) ≤ 4) :
    order P x ∧ 0 ≤ s ∧ s ≤ 12 := by
  have q := near_tip hm h w
  rw [undo] at q
  exact ⟨control lab q.1,q.2⟩

lemma far (hm : 2 ≤ m) {P : Relation m} {x : V m} (hx : order P x)
    {s : ℝ} (hs : T m - 12 ≤ s) :
    orthant (rotate (x-anchor,s)) ∧ 4 < width (rotate (x-anchor,s)) := by
  have d : (2:ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < (m:ℝ)+1 := by positivity
  have hi : ∑ i, (x-anchor : V m) i ≤ m*L m := by
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_card_nsmul univ (x-anchor : V m) (L m)
      (fun i _ => by rw [Pi.sub_apply];linarith [bounds i,hx.1 i])
  have lo : -(m*L m) ≤ ∑ i, (x-anchor : V m) i := by
    have u := sum_le_card_nsmul univ (fun i => -((x-anchor : V m) i)) (L m)
      (fun i _ => by rw [Pi.sub_apply];linarith [bounds i,hx.1 i])
    simp only [sum_neg_distrib,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    linarith
  let z : EndSpace m := (x-anchor,s)
  have u : shift z *((m:ℝ)+1) = 2*((∑ i, (x-anchor : V m) i)-s) := shift_mul z
  have v : shift z ≤ -L m := by
    apply le_of_mul_le_mul_right _ p
    unfold T at hs
    unfold L at *
    linarith [sq_nonneg (m:ℝ)]
  have a : ∀ i, 0 ≤ (rotate z).1 i := by
    intro i
    change 0 ≤ (x i-anchor i)-shift z
    linarith [bounds i,hx.1 i]
  have b : 4 < (rotate z).2 := by
    change 4 < s+shift z
    apply lt_of_mul_lt_mul_right _ p.le
    unfold L at lo
    unfold T at hs
    have sp : 0 < s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right d sp.le]
  exact ⟨⟨a,by linarith⟩,lt_of_lt_of_le b
    (le_add_of_nonneg_left (sum_nonneg fun i _ => a i))⟩

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178
noncomputable section
variable {m : ℕ}

def flipSides (σ : Equiv.Perm (Fin m)) : Space m ≃ Space m where
  toFun p := (p.2.1,p.1 ∘ σ,T m - p.2.2)
  invFun p := (p.2.1 ∘ σ.symm,p.1,T m - p.2.2)
  left_inv p := by simp [Function.comp_def]
  right_inv p := by simp [Function.comp_def]

lemma exchange (P Q : Relation m) (U : Finset (Fin m)) : matching P Q U := by
  intro e d
  let σ := d.val.trans e.val.symm
  refine ⟨flipSides σ,?_,?_⟩
  · intro p q
    have w : ∑ i, (p.1 (σ i) - q.1 (σ i))^2 = ∑ i, (p.1 i - q.1 i)^2 :=
      Equiv.sum_comp σ (fun i => (p.1 i - q.1 i)^2)
    simp only [dist2,flipSides,Equiv.coe_fn_mk,Function.comp_apply,w]
    ring
  intro b p
  have l : right (flipSides σ p) = left p := by
    simp [flipSides,left,right]
  have u : ((flipSides σ p).2.1 ∘ d.val.symm) = p.1 ∘ e.val.symm := by
    funext i
    change p.1 (e.val.symm (d.val (d.val.symm i))) = _
    rw [Equiv.apply_symm_apply];rfl
  rw [chamber,chamber,u,l]

end
end CornerTags

namespace CornerTags
open OMA.S_mo_335178
noncomputable section
variable {m : ℕ}

lemma dissect (hm : 2 ≤ m) {P Q : Relation m} (hp : natural P) (hq : natural Q)
    (U : Finset (Fin m)) : OMA.S_mo_335178.split P Q U := by
  intro b p
  rw [←covers P hp,←covers Q hq]
  have high : 24 < T m := by unfold T;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  constructor
  · rintro ⟨a,v,w⟩
    by_cases c : width (left p) ≤ 4
    · exact Or.inr (Or.inl ⟨a.1,a.2.2.2.2.1,c,v⟩)
    by_cases d : width (right p) ≤ 4
    · exact Or.inr (Or.inr ⟨a.2.1,a.2.2.2.2.2,d,w⟩)
    exact Or.inl ⟨a,(lt_of_not_ge c).le,(lt_of_not_ge d).le⟩
  rintro (⟨a,v,w⟩|⟨x,l,sl,c⟩|⟨y,r,sr,c⟩)
  · exact ⟨a,away U b a.2.2.2.2.1 v,away U (!b) a.2.2.2.2.2 w⟩
  · obtain ⟨y,v,w⟩ := close hm hq l sl
    have q : T m - 12 ≤ T m - p.2.2 := by linarith
    obtain ⟨z,e⟩ := far hm x q
    exact ⟨⟨x,y,v,by linarith,l,z⟩,c,away U (!b) z e.le⟩
  · obtain ⟨x,v,w⟩ := close hm hp r sr
    have q : T m - 12 ≤ p.2.2 := by linarith
    obtain ⟨z,e⟩ := far hm y q
    exact ⟨⟨x,y,by linarith,by linarith,z,r⟩,away U b z e.le,c⟩

end
end CornerTags

open OMA.S_mo_335178 CornerTags

theorem OMA.solution : type_of% @OMA.S_mo_335178.main := by
  intro k m e
  have d : m+1 = 2*half k := by rw [e];exact CornerTags.dim k
  have b : 113 ≤ half k := by unfold OMA.S_mo_335178.half;omega
  have a : 2 ≤ m := by omega
  refine ⟨d,fun z => ⟨undo z,iso z⟩,CornerTags.linear,?_⟩
  intro P Q hP hQ
  obtain ⟨U,_,u⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset (Fin m))) (by simp;omega : half k ≤ (Finset.univ : Finset (Fin m)).card)
  have v : Uᶜ.card + 1 = half k := by
    rw [Finset.card_compl,Fintype.card_fin,u]
    omega
  refine ⟨U,u,v,?_,dissect a hP hQ U,exchange P Q U,cert k P Q⟩
  simp only [intercept,↓reduceIte,Bool.false_eq_true,u,v,←mul_pow]
  norm_num
