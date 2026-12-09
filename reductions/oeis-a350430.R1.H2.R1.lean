import OMAReductions.R_oeis_a350430_R1

/-!
This reduction formalizes the classical local constraints on sixth powers at
2, 3 and 7, and their effect on the exact number of unordered representations.
See Lander, Parkin and Selfridge, "A Survey of Equal Sums of Like Powers"
(1967), section 6. Credit for the catalog reduction: @SebasBlackburn.
-/
namespace OMA.R_oeis_a350430_R1_H2_R1
open OMA.S_oeis_a350430

private lemma mem_ways {N : ℕ} {s : Finset ℕ} :
    s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) ↔
      s ⊆ Finset.Icc 1 N ∧ s.card = 6 ∧ ∑ x ∈ s, x ^ 6 = N ^ 6 := by
  simp [Finset.mem_powersetCard, and_assoc]

/-- The indicators of the terms prime to p count the sixth-power residues. -/
private lemma count_mod {p m : ℕ}
    (hr : ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m]) (s : Finset ℕ) :
    (∑ x ∈ s, x^6) ≡ (s.filter fun x => ¬p ∣ x).card [MOD m] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hv : p ∣ a <;> simpa [hv, ha, Finset.mem_filter, add_comm] using (hr a).add ih

namespace Local
open scoped Classical

open Polynomial

/-- A polynomial with unit linear coefficient and all its other coefficients
divisible by p permutes the residues modulo every power of p. -/
private theorem permutation {p a : ℕ} (pp : 0<p) (cop : a.Coprime p) (k : ℕ)
    (Q : Polynomial (ZMod (p^k))) :
    Function.Surjective (fun x : ZMod (p^k) => a*x+p*Q.eval x) := by
  have : NeZero (p^k) := ⟨(pow_pos pp _).ne'⟩
  apply Finite.surjective_of_injective
  intro x y eq
  obtain ⟨d,ed⟩ := Polynomial.sub_dvd_eval_sub x y Q
  have h : (a+p*d.val).Coprime (p^k) :=
    ((Nat.coprime_add_mul_left_left a p d.val).mpr cop).pow_right k
  have hu : IsUnit ((a:ZMod (p^k))+p*d) := by
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime _ _).mpr h
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  change (a:ZMod (p^k))*x+p*Q.eval x=a*y+p*Q.eval y at eq
  linear_combination eq - (p:ZMod (p^k))*ed

private theorem root_from_polynomial {p m a h n : ℕ} (pp : 0<p) (cop : a.Coprime p)
    (Q : Polynomial ℕ) (expand : ∀ t : ℕ, (1+h*t)^6 = 1+m*(a*t+p*Q.eval t))
    (hn : n%m=1) (k : ℕ) : ∃ x : ℕ, x^6 ≡ n [MOD p^k] := by
  have : NeZero (p^k) := ⟨(pow_pos pp _).ne'⟩
  let f := Nat.castRingHom (ZMod (p^k))
  obtain ⟨z,ez⟩ := permutation pp cop k (Q.map f) (n/m)
  have e : a*z.val+p*Q.eval z.val ≡ n/m [MOD p^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have ev := Polynomial.eval_map_apply (p:=Q) f z.val
    change ((Q.map f).eval (z.val:ZMod (p^k))) = (↑(Q.eval z.val):ZMod (p^k)) at ev
    rw [ZMod.natCast_zmod_val] at ev
    simpa only [ZMod.natCast_zmod_val,←ev] using ez
  refine ⟨1+h*z.val,?_⟩
  rw [expand]
  have b := Nat.mod_add_div n m
  rw [hn] at b
  exact ((e.mul_left m).add_left 1).trans (show 1+m*(n/m) ≡ n [MOD p^k] by rw [b])

/-- Units equal to one modulo 8, 9 or 7 are sixth powers at every precision
at the respective prime 2, 3 or 7. -/
theorem local_unit_root (p m : ℕ) (cases : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))
    {n : ℕ} (unit : n%m=1) (k : ℕ) : ∃ x : ℕ, x^6 ≡ n [MOD p^k] := by
  rcases cases with e|e|e <;> cases e
  · apply root_from_polynomial (p:=2) (m:=8) (a:=3) (h:=4) (by decide) (by decide)
      (15*X^2+80*X^3+240*X^4+384*X^5+256*X^6) _ unit
    intro t; simp; ring
  · apply root_from_polynomial (p:=3) (m:=9) (a:=2) (h:=3) (by decide) (by decide)
      (5*X^2+20*X^3+45*X^4+54*X^5+27*X^6) _ unit
    intro t; simp; ring
  · apply root_from_polynomial (p:=7) (m:=7) (a:=6) (h:=7) (by decide) (by decide)
      (15*X^2+140*X^3+735*X^4+2058*X^5+2401*X^6) _ unit
    intro t; simp; ring

private theorem parameters {p m : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) :
    1<p ∧ 6 < m ∧ m∣p^6 ∧ ∀ x : ℕ, x^6 % m = if p∣x then 0 else 1 := by
  rcases h with e|e|e <;> cases e
  all_goals refine ⟨by decide,by decide,by decide,fun x => ?_⟩
  · have h : ∀ i : Fin 8, i.val^6 % 8 = if 2∣i.val then 0 else 1 := by decide
    have d : 2∣x%8 ↔ 2∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%8,Nat.mod_lt _ (by decide)⟩
  · have h : ∀ i : Fin 9, i.val^6 % 9 = if 3∣i.val then 0 else 1 := by decide
    have d : 3∣x%9 ↔ 3∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%9,Nat.mod_lt _ (by decide)⟩
  · have h : ∀ i : Fin 7, i.val^6 % 7 = if 7∣i.val then 0 else 1 := by decide
    have d : 7∣x%7 ↔ 7∣x := by omega
    simpa [Nat.pow_mod,d] using h ⟨x%7,Nat.mod_lt _ (by decide)⟩


private theorem scale (xs : List ℕ) (c : ℕ) :
    ((xs.map (c*·)).map (·^6)).sum = c^6*(xs.map (·^6)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_pow,Nat.mul_add]

private theorem unscale {p : ℕ} (xs : List ℕ) (all : ∀ x∈xs, p∣x) :
    (xs.map (·/p)).map (p*·) = xs := by
  rw [List.map_map,List.map_congr_left (g:=id) (by
    intro x hx
    exact Nat.mul_div_cancel' (all x hx)),List.map_id]

private theorem unit_count {p m n k : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) {xs : List ℕ}
    (size : xs.length ≤ 6) (eq : (xs.map (·^6)).sum ≡ n [MOD p^(k+6)]) :
    n%m = (xs.filter (fun t => !(p∣t))).length := by
  obtain ⟨_,mb,div,res⟩ := parameters h
  have cnt (ys : List ℕ) : (ys.map (·^6)).sum ≡ (ys.filter (fun t => !(p∣t))).length [MOD m] := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases d : p∣y
      · have e : y^6 ≡ 0 [MOD m] := by simpa [Nat.ModEq,d] using res y
        simpa [d] using e.add ih
      · have e : y^6 ≡ 1 [MOD m] := by simpa [Nat.ModEq,d,Nat.mod_eq_of_lt (by omega : 1 < m)] using res y
        simpa [d,Nat.add_comm] using e.add ih
  have c := (cnt xs).symm.trans (eq.of_dvd (div.trans (pow_dvd_pow p (by omega : 6≤k+6))))
  have le := List.length_filter_le (fun t : ℕ => !(p∣t)) xs
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show (xs.filter (fun t => !(p∣t))).length < m by omega)] using c.symm

/-- At a precision of at least six digits, either the unit count is 1,...,r or
every summand has a factor p and division removes one block of six digits. -/
theorem block_test {p m r k n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r (k+6) n ↔ (0<n%m ∧ n%m≤r) ∨
      (p^6∣n ∧ soluble p r k (n/p^6)) := by
  intro soluble
  obtain ⟨pp,mb,_,_⟩ := parameters h
  constructor
  · rintro ⟨xs,len,eq⟩
    have d := unit_count h (len ▸ hr) eq
    by_cases pos : 0<n%m
    · exact Or.inl ⟨pos,d ▸ len ▸ List.length_filter_le _ _⟩
    right
    have none : (xs.filter (fun t => !(p∣t)))=[] := List.length_eq_zero_iff.mp (by omega)
    have units (x : ℕ) (hx : x∈xs) : p∣x := by
      by_contra miss
      have hit : x∈xs.filter (fun t => !(p∣t)) := List.mem_filter.mpr ⟨hx,by simp [miss]⟩
      simp [none] at hit
    let ys := xs.map (·/p)
    have e := scale ys p
    rw [show ys.map (p*·)=xs from unscale xs units] at e
    have div : p^6 ∣ n := (eq.dvd_iff (pow_dvd_pow p (by omega))).mp (e ▸ dvd_mul_right _ _)
    refine ⟨div,ys,by simpa [ys] using len,?_⟩
    rw [e,←Nat.mul_div_cancel' div,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]] at eq
    exact Nat.ModEq.mul_left_cancel' (pow_pos (by omega : 0<p) 6).ne' eq
  · rintro (⟨pos,le⟩|⟨div,ys,len,eq⟩)
    · let u := 1+m*(n/m)
      have hu : u%m=1 := by simp [u,Nat.mod_eq_of_lt (by omega : 1 < m)]
      obtain ⟨x,root⟩ := local_unit_root p m h hu (k+6)
      let d := n%m
      let xs := x :: (List.replicate (d-1) 1 ++ List.replicate (r-d) 0)
      refine ⟨xs,?_,?_⟩
      · simp [xs]; dsimp [d]; omega
      · have sum : (xs.map (·^6)).sum = x^6+(d-1) := by simp [xs]
        have base : u+(d-1)=n := by have e := Nat.mod_add_div n m; dsimp [d,u]; omega
        rw [sum,←base]
        exact root.add_right _
    · refine ⟨ys.map (p*·),by simpa using len,?_⟩
      rw [scale,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]]
      have e : p^6*(n/p^6)=n := Nat.mul_div_cancel' div
      exact (eq.mul_left' (p^6)).trans (show p^6*(n/p^6) ≡ n [MOD p^6*p^k] by rw [e])

/-- Complete test at all p-power precisions. The residual unit count is read modulo
8, 9 or 7 after removing whole sixth powers of the corresponding prime. -/
theorem soluble_all_iff {p m r n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, soluble p r k n) ↔ n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r := by
  intro soluble
  obtain ⟨pp,mb,divM,_⟩ := parameters h
  have B : 1<p^6 := one_lt_pow₀ pp (by decide)
  constructor
  · intro all
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases zero : n=0
      · exact Or.inl zero
      by_cases good : 0<n%m ∧ n%m≤r
      · exact Or.inr ⟨0,n,by simp,good⟩
      have down (k : ℕ) := ((block_test h hr).mp (all (k+6))).resolve_left good
      have dd := (down 0).1
      have lt : n/p^6 < n := Nat.div_lt_self (by omega) B
      rcases ih (n/p^6) lt (fun k => (down k).2) with vz|⟨j,u,e,d,c⟩
      · have mul := Nat.mul_div_cancel' dd; rw [vz,mul_zero] at mul; exact Or.inl mul.symm
      · refine Or.inr ⟨j+1,u,?_,d,c⟩
        calc
          n = p^6*(n/p^6) := (Nat.mul_div_cancel' dd).symm
          _ = _ := by rw [e,show 6*(j+1)=6+6*j by omega,pow_add]; ring
  · rintro (rfl|⟨j,u,rfl,d,c⟩) k
    · exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    · have high := (block_test (k:=k) h hr).mpr (Or.inl ⟨d,c⟩)
      obtain ⟨xs,len,eq⟩ := high
      refine ⟨xs.map (p^j*·),by simpa using len,?_⟩
      rw [scale,←pow_mul,mul_comm j]
      exact (eq.of_dvd (pow_dvd_pow p (by omega : k≤k+6))).mul_left _

/-- The leading residue of the residual after the unique p-unit is removed. -/
theorem residual_digit {p m n x : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) {s : Finset ℕ} (card : s.card=6)
    (mem : x∈s) (sum : ∑ t ∈ s, t^6=n^6) (smaller : x<n) (all : ∀ t∈s.erase x, p∣t) :
    ∃ j u : ℕ, n^6-x^6=p^(6*(j+1))*u ∧ 0<u%m ∧ u%m≤5 := by
  let soluble (p r k n : ℕ) : Prop :=
    ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
  let xs := (s.erase x).toList
  let ys := xs.map (·/p)
  have hxs : ∀ t∈xs, p∣t := by simpa only [xs,Finset.mem_toList] using all
  have size : ys.length=5 := by simp [ys,xs,Finset.card_erase_of_mem mem,card]
  have e : n^6-x^6 = p^6*(ys.map (·^6)).sum := by
    have atx := Finset.sum_erase_add s (·^6) mem
    rw [sum] at atx
    rw [←scale ys p,show ys.map (p*·)=xs from unscale xs hxs]
    dsimp [xs]; rw [Finset.sum_map_toList]; omega
  have pos : 0 < n^6-x^6 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left smaller (by decide))
  have ls (k : ℕ) : soluble p 5 k (ys.map (·^6)).sum := ⟨ys,size,Nat.ModEq.refl _⟩
  rcases (soluble_all_iff rule (by decide)).mp ls with vz|⟨j,u,ev,d,c⟩
  · rw [e,vz,mul_zero] at pos; omega
  · exact ⟨j,u,by rw [e,ev,show 6*(j+1)=6+6*j by omega,pow_add,mul_assoc],d,c⟩

open Filter Topology


theorem class_count_step {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) (b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes p r (b+1)).card = r*(p^6/m)*p^(6*b)+(classes p r b).card := by
  intro soluble classes
  classical
  have pars : 1 < p ∧ 6 < m ∧ m ∣ p^6 := by rcases h with e|e|e <;> cases e <;> decide
  let t := (p^6/m)*p^(6*b)
  let P := Finset.range t ×ˢ Finset.Icc 1 r
  let f := fun v : ℕ × ℕ => m*v.1+v.2
  let U := P.image f
  let V := (classes p r b).image (p^6*·)
  have six : 6*(b+1)=6*b+6 := by omega
  have den : p^(6*(b+1))=p^6*p^(6*b) := by rw [six,pow_add,mul_comm]
  have num : p^(6*(b+1))=m*t := by rw [den]; dsimp [t]; rw [←mul_assoc,Nat.mul_div_cancel' pars.2.2]
  have rangeU {x : ℕ} : x∈U ↔ x<p^(6*(b+1)) ∧ 0<x%m ∧ x%m≤r := by
    rw [num]
    constructor
    · intro h
      obtain ⟨⟨a,d⟩,mem,rfl⟩ := Finset.mem_image.mp h
      have bound := Finset.mem_range.mp (Finset.mem_product.mp mem).1
      obtain ⟨pos,le⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp mem).2
      change m*a+d < m*t ∧ 0<(m*a+d)%m ∧ (m*a+d)%m≤r
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : d < m)]
      refine ⟨?_,pos,le⟩
      calc
        _ < m*a+m := Nat.add_lt_add_left (by omega) _
        _ = m*(a+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ bound
    · rintro ⟨bound,pos,le⟩
      refine Finset.mem_image.mpr ⟨(x/m,x%m),Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_Icc.mpr ⟨pos,le⟩⟩,?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using bound)
      · dsimp [f]; rw [add_comm,Nat.mod_add_div]
  have rangeV {x : ℕ} : x∈V ↔ x<p^(6*(b+1)) ∧ p^6∣x ∧ soluble p r (6*b) (x/p^6) := by
    rw [den]
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨bound,valid⟩ := Finset.mem_filter.mp ha
      exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp bound) (pow_pos (by omega) _),
        dvd_mul_right _ _,by simpa [Nat.mul_div_cancel_left _ (pow_pos (by omega : 0<p) 6)] using valid⟩
    · rintro ⟨bound,div,valid⟩
      refine Finset.mem_image.mpr ⟨x/p^6,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,valid⟩,Nat.mul_div_cancel' div⟩
      exact (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).mpr (by simpa [mul_comm] using bound)
  have same : classes p r (b+1) = U ∪ V := by
    ext x
    simp only [classes,Finset.mem_filter,Finset.mem_range,Finset.mem_union,rangeU,rangeV]
    have test : soluble p r (6*b+6) x ↔ (0<x%m ∧ x%m≤r) ∨
        p^6∣x ∧ soluble p r (6*b) (x/p^6) := block_test h hr
    rw [six,test]
    tauto
  have disjoint : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hu hv
    exact (Nat.ne_of_gt (rangeU.mp hu).2.1) (Nat.mod_eq_zero_of_dvd (pars.2.2.trans (rangeV.mp hv).2.1))
  have inj : Set.InjOn f (↑P : Set (ℕ × ℕ)) := by
    rintro ⟨a,c⟩ one ⟨d,e⟩ two eq
    have sc := Finset.mem_Icc.mp (Finset.mem_product.mp one).2
    have se := Finset.mem_Icc.mp (Finset.mem_product.mp two).2
    change m*a+c=m*d+e at eq
    have rem := congrArg (·%m) eq
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : c < m),Nat.mod_eq_of_lt (by omega : e < m)] at rem
    refine Prod.ext ?_ rem
    change a=d
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
  rw [same,Finset.card_union_of_disjoint disjoint,show U.card=P.card from Finset.card_image_of_injOn inj,
    show V.card=(classes p r b).card from Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0<p) 6) eq)]
  simp [P,t,Nat.mul_comm,Nat.mul_assoc]

/-- Exact finite count, expressed without division of the resulting cardinality. -/
theorem class_count_exact {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) (b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (p^6-1)*(classes p r b).card + r*(p^6/m) =
      (p^6-1)+r*(p^6/m)*p^(6*b) := by
  intro soluble classes
  induction b with
  | zero =>
    have eq : classes p r 0={0} := by
      ext x
      simp only [classes,Finset.mem_filter,Finset.mem_range,Nat.mul_zero,pow_zero,Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨by decide, List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    simp [eq]
  | succ b ih =>
    have step_count : (classes p r (b+1)).card = r*(p^6/m)*p^(6*b)+(classes p r b).card := class_count_step h hr b
    rw [step_count,show 6*(b+1)=6*b+6 by omega,pow_add]
    rcases h with e|e|e <;> cases e <;> norm_num1 at ih ⊢ <;> nlinarith only [ih]

/-- Limiting share of all residues that pass the congruence test. -/
theorem residue_proportion {p m r : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    Tendsto (fun b : ℕ => ((classes p r b).card:ℝ) / (p:ℝ)^(6*b))
      atTop (𝓝 ((r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1))) := by
  intro soluble classes
  have pp : 1<p := by rcases h with e|e|e <;> cases e <;> decide
  let L : ℝ := (r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1)
  have eq (b : ℕ) : ((classes p r b).card:ℝ) / (p:ℝ)^(6*b) =
      L+(1-L)*((1:ℝ)/(p:ℝ)^6)^b := by
    have raw := class_count_exact h hr b
    rw [div_pow,one_pow,←pow_mul]
    dsimp [L]
    have cast := congrArg (fun a : ℕ => (a:ℝ)) raw
    have p1 : 1≤p^6 := one_le_pow₀ pp.le
    push_cast [Nat.cast_sub p1] at cast
    have hp : 0 < (p:ℝ) := by exact_mod_cast (zero_lt_one.trans pp)
    have base : 1 < (p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
    field_simp [(sub_pos.mpr base).ne',hp.ne']
    linear_combination cast
  have base : 1<(p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(p:ℝ)^6)
    (by have hp : 0 < (p:ℝ)^6 := by positivity
        apply (div_lt_iff₀ hp).mpr
        simpa only [one_mul] using base)
  simpa only [eq,mul_zero,add_zero] using (tendsto_const_nhds (x:=L)).add (geo.const_mul (1-L))

private theorem combine_lists {a b : ℕ} (cop : a.Coprime b) {xs ys : List ℕ}
    (len : xs.length=ys.length) : ∃ zs : List ℕ, zs.length=xs.length ∧
    (zs.map (·^6)).sum ≡ (xs.map (·^6)).sum [MOD a] ∧
    (zs.map (·^6)).sum ≡ (ys.map (·^6)).sum [MOD b] := by
  induction xs generalizing ys with
  | nil => have e : ys=[] := List.length_eq_zero_iff.mp len.symm; subst ys; exact ⟨[],rfl,.rfl,.rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨tail,size,ha,hb⟩ := ih (by simpa using len)
      let z := Nat.chineseRemainder cop x y
      exact ⟨z.val::tail,by simpa using size, (z.property.1.pow 6).add ha,(z.property.2.pow 6).add hb⟩

private theorem soluble_mul {p q r k n : ℕ} (cop : p.Coprime q) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble (p*q) r k n ↔ soluble p r k n ∧ soluble q r k n := by
  intro soluble
  have pq := (cop.pow_left k).pow_right k
  constructor
  · rintro ⟨xs,len,eq⟩
    rw [mul_pow] at eq
    obtain ⟨a,b⟩ := (Nat.modEq_and_modEq_iff_modEq_mul pq).mpr eq
    exact ⟨⟨xs,len,a⟩,⟨xs,len,b⟩⟩
  · rintro ⟨⟨xs,a,hx⟩,⟨ys,b,hy⟩⟩
    obtain ⟨zs,len,u,v⟩ := combine_lists pq (a.trans b.symm)
    refine ⟨zs,len.trans a,?_⟩
    rw [mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul pq).mp ⟨u.trans hx,v.trans hy⟩

/-- A common list of r summands exists modulo each power of 42 exactly
when the three local criteria hold separately. -/
theorem simultaneous_iff {r n : ℕ} (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, soluble 42 r k n) ↔ n=0 ∨
      ∀ p m : ℕ, ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) → ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r := by
  intro soluble
  have split (k : ℕ) : soluble 42 r k n ↔
      (soluble 2 r k n ∧ soluble 3 r k n) ∧ soluble 7 r k n := by
    have first : soluble 42 r k n ↔ soluble 6 r k n ∧ soluble 7 r k n :=
      soluble_mul (by decide : (6:ℕ).Coprime 7)
    have second : soluble 6 r k n ↔ soluble 2 r k n ∧ soluble 3 r k n :=
      soluble_mul (by decide : (2:ℕ).Coprime 3)
    rw [first,second]
  constructor
  · intro all
    by_cases z : n=0
    · exact Or.inl z
    right
    intro p m h
    apply ((soluble_all_iff h hr).mp ?_).resolve_left z
    intro k
    obtain ⟨⟨a,b⟩,c⟩ := (split k).mp (all k)
    rcases h with e|e|e <;> cases e <;> assumption
  · intro h k
    apply (split k).mpr
    have atp (p m : ℕ) (g : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) : soluble p r k n := by
      apply (soluble_all_iff g hr).mpr _ k
      rcases h with e|each
      · exact Or.inl e
      · exact Or.inr (each p m g)
    exact ⟨⟨atp 2 8 (Or.inl rfl),atp 3 9 (Or.inr (Or.inl rfl))⟩,atp 7 7 (Or.inr (Or.inr rfl))⟩

private theorem distinct_lifts (M : ℕ) (pos : 0<M) (xs : List ℕ) :
    ∃ ys : List ℕ, ys.length=xs.length ∧ ys.Nodup ∧ (∀ y∈ys, 0<y) ∧
      (ys.map (·^6)).sum ≡ (xs.map (·^6)).sum [MOD M] := by
  induction xs with
  | nil => exact ⟨[],rfl,List.nodup_nil,by simp,.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,len,unique,positive,eq⟩ := ih
    let y := x+M*(ys.sum+1)
    have above : ys.sum<y := by
      have e := Nat.mul_le_mul_right (ys.sum+1) pos
      dsimp [y]; omega
    have fresh : y∉ys := fun h => (Nat.not_le_of_lt above) (List.single_le_sum (fun a _ => Nat.zero_le a) _ h)
    have yy : y ≡ x [MOD M] := by simp [y,Nat.ModEq]
    refine ⟨y::ys,by simpa using len,List.nodup_cons.mpr ⟨fresh,unique⟩,?_,(yy.pow 6).add eq⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · omega
    · exact positive _ mem

/-- At each finite modulus the same residue can be witnessed by distinct positive integers. -/
theorem distinct_positive_iff {p r k n : ℕ} (hp : 0<p) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r k n ↔ ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
      (∀ x∈xs, 0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  intro soluble
  constructor
  · rintro ⟨xs,len,eq⟩
    obtain ⟨ys,sz,unique,pos,mod⟩ := distinct_lifts (p^k) (pow_pos hp _) xs
    exact ⟨ys,sz.trans len,unique,pos,mod.trans eq⟩
  · rintro ⟨xs,len,_,_,eq⟩; exact ⟨xs,len,eq⟩

private theorem soluble_congr {p r k n u : ℕ} (eq : n ≡ u [MOD p^k]) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r k n ↔ soluble p r k u := by
  intro soluble
  constructor
  · rintro ⟨xs,sz,h⟩; exact ⟨xs,sz,h.trans eq⟩
  · rintro ⟨xs,sz,h⟩; exact ⟨xs,sz,h.trans eq.symm⟩

private theorem class_product {p q : ℕ} (pp : 0<p) (qq : 0<q) (cop : p.Coprime q) (r b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes (p*q) r b).card = (classes p r b).card*(classes q r b).card := by
  intro soluble classes
  classical
  let k := 6*b
  let A := p^k
  let B := q^k
  have ap : 0<A := pow_pos pp _
  have bp : 0<B := pow_pos qq _
  have ab : A.Coprime B := (cop.pow_left k).pow_right k
  rw [←Finset.card_product]
  apply Finset.card_bij (fun x _ => (x%A,x%B))
  · intro x hx
    have valid := (soluble_mul cop).mp (Finset.mem_filter.mp hx).2
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ ap),
        (soluble_congr (Nat.mod_modEq x A)).mpr valid.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ bp),
        (soluble_congr (Nat.mod_modEq x B)).mpr valid.2⟩⟩
  · intro x hx y hy eq
    have v : x ≡ y [MOD A*B] := (Nat.modEq_and_modEq_iff_modEq_mul ab).mp
      ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    exact v.eq_of_lt_of_lt (by simpa only [A,B,k,←mul_pow] using Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (by simpa only [A,B,k,←mul_pow] using Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  · rintro ⟨x,y⟩ hit
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hit
    obtain ⟨xlt,xv⟩ := Finset.mem_filter.mp hx
    obtain ⟨ylt,yv⟩ := Finset.mem_filter.mp hy
    let z := Nat.chineseRemainder ab x y
    have zlt := Nat.chineseRemainder_lt_mul ab x y ap.ne' bp.ne'
    refine ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,(soluble_mul cop).mpr
      ⟨(soluble_congr z.property.1).mpr xv,(soluble_congr z.property.2).mpr yv⟩⟩,?_⟩
    · simpa only [mul_pow] using zlt
    · exact Prod.ext ((show z.val%A=x%A from z.property.1).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp xlt)))
        ((show z.val%B=y%B from z.property.2).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp ylt)))

/-- Exact product law for the number of admissible residues of a common sum modulo powers of 42. -/
theorem simultaneous_count (r b : ℕ) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    (classes 42 r b).card = (classes 2 r b).card*(classes 3 r b).card*(classes 7 r b).card := by
  intro soluble classes
  rw [show 42=2*3*7 by decide,class_product (p:=2*3) (q:=7) (by decide) (by decide) (by decide),
    class_product (p:=2) (q:=3) (by decide) (by decide) (by decide)]

open Filter Topology in
/-- Limiting share of residues admissible simultaneously at 2, 3, and 7. -/
theorem simultaneous_proportion {r : ℕ} (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    let classes (p r b : ℕ) : Finset ℕ :=
      (Finset.range (p^(6*b))).filter (soluble p r (6*b))
    Tendsto (fun b : ℕ => ((classes 42 r b).card:ℝ) / 42^(6*b)) atTop
      (𝓝 (343*(r:ℝ)^3/169936)) := by
  intro soluble classes
  rw [show 343*(r:ℝ)^3/169936 = ((r:ℝ)*8/63)*(r*81/728)*(r*16807/117648) by ring]
  have a := residue_proportion (p:=2) (m:=8) (Or.inl rfl) hr
  have b := residue_proportion (p:=3) (m:=9) (Or.inr (Or.inl rfl)) hr
  have c := residue_proportion (p:=7) (m:=7) (Or.inr (Or.inr rfl)) hr
  have t := (a.mul b).mul c
  norm_num1 at t
  convert t using 1
  funext n
  rw [simultaneous_count,show (42:ℝ)=2*3*7 by norm_num,mul_pow,mul_pow]
  push_cast
  ring

open Filter Topology

private theorem residue_frequency {d : ℕ} (hd : 0 < d) (a : ℕ) :
    Tendsto (fun N : ℕ => (N.count (· ≡ a [MOD d]) : ℝ)/N) atTop (𝓝 (1/(d:ℝ))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have Np : (0:ℝ) < N := by exact_mod_cast hN
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have cnt := Nat.count_modEq_card N hd a
  have lo : N/d ≤ N.count (· ≡ a [MOD d]) := by omega
  have hi : N.count (· ≡ a [MOD d]) ≤ N/d+1 := by split at cnt <;> omega
  have floorL := Nat.div_mul_le_self N d
  have floorU := Nat.mod_add_div N d
  have rem := Nat.mod_lt N hd
  have above : N ≤ (N/d+1)*d := by nlinarith only [floorU,rem]
  have lower : N ≤ N.count (· ≡ a [MOD d])*d+d := by nlinarith only [above,Nat.mul_le_mul_right d lo]
  have upper : N.count (· ≡ a [MOD d])*d ≤ N+d := by nlinarith only [floorL,Nat.mul_le_mul_right d hi]
  have lo' : (N:ℝ) ≤ (N.count (· ≡ a [MOD d]):ℝ)*d+d := by exact_mod_cast lower
  have hi' : (N.count (· ≡ a [MOD d]):ℝ)*d ≤ N+d := by exact_mod_cast upper
  rw [Real.dist_eq,abs_le]
  constructor <;> field_simp [Np.ne',dp.ne'] <;> linarith only [lo',hi']

private theorem classes_frequency {d : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (inside : ∀ a ∈ S, a < d) :
    let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
      (((Finset.range N).filter P).card:ℝ)/N
    Tendsto (proportion (fun n => n%d∈S)) atTop (𝓝 ((S.card:ℝ)/d)) := by
  intro proportion
  classical
  have h := tendsto_finsetSum S (fun a ha => residue_frequency hd a)
  have e (N : ℕ) : proportion (fun n => n%d∈S) N = ∑ a∈S, (N.count (· ≡ a [MOD d]):ℝ)/N := by
    rw [←Finset.sum_div,←Nat.cast_sum]
    dsimp only [proportion]
    congr 2
    calc
      _ = ∑ j∈S, ((Finset.range N).filter (fun n => n%d=j)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S (·%d)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Nat.count_eq_card_filter_range]
        simp only [Nat.ModEq,Nat.mod_eq_of_lt (inside a ha)]
  rw [show proportion (fun n => n%d∈S) = _ from funext e]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using h

/-- The only residue whose finite test may be inconclusive is zero modulo the full precision. -/
theorem complete_away_from_zero {p m r b n : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r (6*b) n → ¬p^(6*b)∣n → ∀ k, soluble p r k n := by
  intro soluble valid away
  induction b generalizing n with
  | zero => simp at away
  | succ b ih =>
    have test : soluble p r (6*b+6) n ↔ (0<n%m ∧ n%m≤r) ∨ p^6∣n ∧ soluble p r (6*b) (n/p^6) := block_test rule hr
    rw [show 6*(b+1)=6*b+6 by omega,test] at valid
    rcases valid with good|⟨div,down⟩
    · apply (soluble_all_iff rule hr).mpr
      exact Or.inr ⟨0,n,by simp,good⟩
    have hd := Nat.mul_div_cancel' div
    have limited : ¬p^(6*b)∣n/p^6 := by
      intro h
      apply away
      rw [show 6*(b+1)=6+6*b by omega,pow_add,←hd]
      exact Nat.mul_dvd_mul_left _ h
    have all := ih down limited
    intro k
    obtain ⟨xs,sz,eq⟩ := (block_test (k:=k) rule hr).mpr (Or.inr ⟨div,all k⟩)
    exact ⟨xs,sz,eq.of_dvd (pow_dvd_pow p (by omega))⟩

open Classical in
/-- The natural density of integers soluble at every power of the given prime. -/
theorem all_precision_density {p m r : ℕ} (rule : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => ∀ k, soluble p r k n)).card:ℝ)/N)
      atTop (𝓝 ((r:ℝ)*(p^6/m:ℕ)/((p:ℝ)^6-1))) := by
  intro soluble
  classical
  let classes (p r b : ℕ) : Finset ℕ :=
    (Finset.range (p^(6*b))).filter (soluble p r (6*b))
  let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
    (((Finset.range N).filter P).card:ℝ)/N
  have pp : 1 < p := by rcases rule with e|e|e <;> cases e <;> decide
  let P := fun n => ∀ k, soluble p r k n
  change Tendsto (proportion P) _ _
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have ep : 0 < ε/5 := by positivity
  have u := residue_proportion rule hr
  have z : Tendsto (fun b : ℕ => 1/(p:ℝ)^(6*b)) atTop (𝓝 0) := by
    have bp : (1:ℝ)<(p:ℝ)^6 := one_lt_pow₀ (by exact_mod_cast pp) (by decide)
    have gz := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(p:ℝ)^6)
      (show 1/(p:ℝ)^6<1 by rw [div_lt_iff₀ (by positivity : (0:ℝ)<(p:ℝ)^6)]; simpa)
    simpa only [div_pow,one_pow,←pow_mul] using gz
  obtain ⟨b,ub,zb⟩ := ((Metric.tendsto_nhds.mp u _ ep).and (Metric.tendsto_nhds.mp z _ ep)).exists
  let d := p^(6*b)
  let S := classes p r b
  have hd : 0 < d := pow_pos (by omega) _
  have modded (n : ℕ) : n%d∈S ↔ soluble p r (6*b) n := by
    change n%d ∈ (Finset.range d).filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hd,true_and]
    constructor <;> rintro ⟨xs,sz,eq⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n d)⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n d).symm⟩
  have fs : Tendsto (proportion (fun n => n%d∈S)) atTop (𝓝 ((S.card:ℝ)/d)) := classes_frequency hd S (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have zs : Tendsto (proportion (fun n => n%d∈({0}:Finset ℕ))) atTop (𝓝 ((({0}:Finset ℕ).card:ℝ)/d)) := classes_frequency hd {0} (by simpa using hd)
  filter_upwards [Metric.tendsto_nhds.mp fs _ ep,Metric.tendsto_nhds.mp zs _ ep] with N us vs
  have two : proportion P N ≤ proportion (fun n => n%d∈S) N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨mem,valid⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem,(modded n).mpr (valid _)⟩
  have one : proportion (fun n => n%d∈S) N ≤ proportion P N + proportion (fun n => n%d∈({0}:Finset ℕ)) N := by
    simp only [proportion,←add_div,←Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    by_cases g : n%d∈S
    · by_cases v : d∣n
      · simp only [Finset.mem_singleton,Nat.mod_eq_zero_of_dvd v,if_true]; split_ifs <;> omega
      · have good : ∀ k, soluble p r k n := complete_away_from_zero rule hr ((modded n).mp g) v
        simp only [if_pos g,if_pos good]; omega
    · simp [g]
  have cast : (d:ℝ)=(p:ℝ)^(6*b) := by simp [d]
  simp only [Real.dist_eq] at ub zb us vs ⊢
  rw [abs_lt] at ub us vs ⊢
  simp only [sub_zero,abs_lt] at zb
  rw [Finset.card_singleton,Nat.cast_one,cast] at vs
  rw [cast] at us
  change - (ε/5) < (S.card:ℝ)/(p:ℝ)^(6*b)-_ ∧ (S.card:ℝ)/(p:ℝ)^(6*b)-_ < ε/5 at ub
  constructor <;> linarith

/-- Natural density of integers that are sums of r sixth powers at every
power of 42. The representing list may vary with the precision. -/
theorem simultaneous_natural_density {r : ℕ} (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => ∀ k, soluble 42 r k n)).card:ℝ)/N)
      atTop (𝓝 (343*(r:ℝ)^3/169936)) := by
  intro soluble
  classical
  let proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
    (((Finset.range N).filter P).card:ℝ)/N
  let classes (p r b : ℕ) : Finset ℕ :=
    (Finset.range (p^(6*b))).filter (soluble p r (6*b))
  let P := fun n => ∀ k, soluble 42 r k n
  let L := 343*(r:ℝ)^3/169936
  change Tendsto (proportion P) _ (𝓝 L)
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have ep : 0 < ε/10 := by positivity
  have u : Tendsto (fun b : ℕ => ((classes 42 r b).card:ℝ) / 42^(6*b)) atTop (𝓝 L) :=
    simultaneous_proportion hr
  have z : Tendsto (fun b : ℕ => (1:ℝ)/2^(6*b)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,←pow_mul] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2^6) (by norm_num : (1:ℝ)/2^6 < 1)
  obtain ⟨b,ub,zb⟩ := ((Metric.tendsto_nhds.mp u _ ep).and (Metric.tendsto_nhds.mp z _ ep)).exists
  let q := fun p : ℕ => p^(6*b)
  let S := classes 42 r b
  let M := fun p n : ℕ => n%(q p)=0
  have dp {p : ℕ} (hp : 0 < p) : 0 < q p := pow_pos hp _
  have modded (n : ℕ) : n%(q 42)∈S ↔ soluble 42 r (6*b) n := by
    change n%(q 42) ∈ (Finset.range (q 42)).filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ (dp (by decide : 0 < 42)),true_and]
    constructor <;> rintro ⟨xs,sz,eq⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n _)⟩
    · exact ⟨xs,sz,eq.trans (Nat.mod_modEq n _).symm⟩
  have covered (n : ℕ) (h : n%(q 42)∈S) (h₂ : ¬M 2 n) (h₃ : ¬ M 3 n) (h₇ : ¬M 7 n) : P n := by
    apply (simultaneous_iff hr).mpr
    by_cases hz : n=0
    · exact Or.inl hz
    right
    intro p m rule
    have div : p ∣ 42 := by rcases rule with g|g|g <;> cases g <;> decide
    obtain ⟨xs,l,eq⟩ := (modded n).mp h
    have localValid : soluble p r (6*b) n := ⟨xs,l,eq.of_dvd (pow_dvd_pow_of_dvd div _)⟩
    have away : ¬ q p ∣ n := by
      rcases rule with g|g|g <;> cases g <;> intro hd <;> first
        | exact h₂ (Nat.mod_eq_zero_of_dvd hd)
        | exact h₃ (Nat.mod_eq_zero_of_dvd hd)
        | exact h₇ (Nat.mod_eq_zero_of_dvd hd)
    have all := complete_away_from_zero rule hr localValid away
    exact ((soluble_all_iff rule hr).mp all).resolve_left hz
  have fs : Tendsto (proportion (fun n => n%(q 42)∈S)) atTop (𝓝 ((S.card:ℝ)/(q 42))) :=
    classes_frequency (dp (by decide)) S (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have zeroFrequency (p : ℕ) (pp : 0 < p) : Tendsto (proportion (M p)) atTop (𝓝 (1/(q p:ℝ))) := by
    have h := classes_frequency (dp pp) ({0}:Finset ℕ) (by simpa using dp pp)
    simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one] using h
  filter_upwards [Metric.tendsto_nhds.mp fs _ ep,Metric.tendsto_nhds.mp (zeroFrequency 2 (by decide)) _ ep,
    Metric.tendsto_nhds.mp (zeroFrequency 3 (by decide)) _ ep,Metric.tendsto_nhds.mp (zeroFrequency 7 (by decide)) _ ep] with N us z₂ z₃ z₇
  have upper : proportion P N ≤ proportion (fun n => n%(q 42)∈S) N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨mem,valid⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem,(modded n).mpr (valid _)⟩
  have lower : proportion (fun n => n%(q 42)∈S) N ≤ proportion P N +
      proportion (M 2) N + proportion (M 3) N + proportion (M 7) N := by
    simp only [proportion,←add_div,←Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    simp only [Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    have claim := covered n
    change (if n%(q 42)∈S then 1 else 0) ≤ (if P n then 1 else 0)+(if M 2 n then 1 else 0)+
      (if M 3 n then 1 else 0)+(if M 7 n then 1 else 0)
    split_ifs <;> first | decide | omega | simp_all
  have small (p : ℕ) (hp : 2 ≤ p) : 1/(q p:ℝ) ≤ (1:ℝ)/2^(6*b) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_le_pow_left hp (6*b)
  have fb : (↑(q 42):ℝ)=(42:ℝ)^(6*b) := by simp [q]
  simp only [Real.dist_eq,abs_lt] at ub zb us z₂ z₃ z₇ ⊢
  simp only [sub_zero] at zb
  rw [fb] at us
  change - (ε/10) < (S.card:ℝ)/(42:ℝ)^(6*b)-L ∧ (S.card:ℝ)/(42:ℝ)^(6*b)-L < ε/10 at ub
  constructor <;> linarith only [ub.1,ub.2,zb.2,us.1,us.2,z₂.2,z₃.2,z₇.2,
    small 2 (by decide),small 3 (by decide),small 7 (by decide),upper,lower,pos]

end Local

namespace SixthGoodPrimes
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- A multiplicatively closed set covers the field by three summands if its
fourth power in size exceeds the cube of the field size. -/
theorem three_sums_of_large (H : Finset (ZMod p))
    (closed : ∀ u∈H, ∀ v∈H, u*v∈H)
    (large : (p:ℝ)^3 < (H.card:ℝ)^4) (n : ZMod p) :
    ∃ x∈H, ∃ y∈H, ∃ z∈H, x+y+z=n := by
  classical
  let line (v : H × H) (a : ZMod p) : ZMod p := v.1.val + a*v.2.val
  let hits (a t : ZMod p) : ℝ := ∑ w : H × H, if t = line w a then 1 else 0
  have total (a : ZMod p) :
      ∑ t, hits a t = (H.card : ℝ)^2 := by
    unfold hits
    rw [sum_comm]
    simp [Fintype.card_prod,pow_two]

  have coincidences (a : ZMod p) :
      ∑ t, (hits a t)^2 =
        ∑ w : H × H, ∑ v : H × H, if line w a = line v a then (1:ℝ) else 0 := by
    unfold hits
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp

  have collision_bound (w v : H × H) :
      (∑ a, if line w a = line v a then (1:ℝ) else 0) ≤
        1 + if w=v then (p:ℝ) else 0 := by
    classical
    by_cases h : w=v
    · subst v; simp [ZMod.card]
    rw [if_neg h,add_zero]
    by_cases one : ∃ a, line w a = line v a
    · obtain ⟨a,eq⟩ := one
      have uniq (b : ZMod p) : line w b = line v b ↔ b=a := by
        refine ⟨fun eb => ?_,fun e => e ▸ eq⟩
        have slope : w.2.val ≠ v.2.val := by
          intro es
          apply h
          apply Prod.ext _ (Subtype.ext es)
          apply Subtype.ext
          unfold line at eq
          simpa only [es,add_left_inj] using eq
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (b-a)*(w.2.val-v.2.val)=0 by
          unfold line at eq eb
          linear_combination eb-eq)).resolve_right (sub_ne_zero.mpr slope)
      simp_rw [uniq]
      simp
    · have none (a) : line w a ≠ line v a := fun e => one ⟨a,e⟩
      simp [none]

  have energy_bound :
      ∑ a, ∑ t, (hits a t)^2 ≤ (p:ℝ)*H.card^2 + H.card^4 := by
    classical
    simp_rw [coincidences]
    rw [sum_comm]
    calc
      _ = ∑ w : H × H, ∑ v : H × H, ∑ a,
            if line w a = line v a then (1:ℝ) else 0 := by
              apply sum_congr rfl; intro w _; rw [sum_comm]
      _ ≤ ∑ w : H × H, ∑ v : H × H, (1 + if w=v then (p:ℝ) else 0) :=
        sum_le_sum fun w _ => sum_le_sum fun v _ => collision_bound w v
      _ = _ := by simp [sum_add_distrib,Fintype.card_prod]; ring
  have incidence_variance : ∑ a, ∑ t, ((p:ℝ)*hits a t-H.card^2)^2 ≤ p^3*H.card^2 := by
    have sumAll : ∑ a, ∑ t, hits a t = (p:ℝ)*H.card^2 := by simp [total,ZMod.card]
    have expand (a t : ZMod p) :
        ((p:ℝ)*hits a t-H.card^2)^2 = p^2*(hits a t)^2 -
          (2*p*H.card^2)*hits a t + H.card^4 := by ring
    simp_rw [expand]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    rw [sumAll]
    have e := mul_le_mul_of_nonneg_left energy_bound (sq_nonneg (p:ℝ))
    linarith
  by_contra none
  let M := H.image (fun z => n-z)
  have cm : M.card=H.card := card_image_of_injective _ (fun u v h => by simpa using h)
  have zero (a) (ha : a∈H) (t) (ht : t∈M) : hits a t=0 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    apply sum_eq_zero
    intro w _
    apply if_neg
    intro eq
    exact none ⟨w.1.val,w.1.property,a*w.2.val,closed a ha _ w.2.property,
      z,hz,by unfold line at eq; linear_combination -eq⟩
  let F (a t : ZMod p) := ((p:ℝ)*hits a t-H.card^2)^2
  have entry (a) (ha : a∈H) (t) (ht : t∈M) : F a t = (H.card:ℝ)^4 := by
    dsimp only [F]
    rw [zero a ha t ht]; ring
  have box : ∑ a∈H, ∑ t∈M, F a t = (H.card:ℝ)^6 := by
    calc
      _ = ∑ a∈H, ∑ _t∈M, (H.card:ℝ)^4 :=
        sum_congr rfl (fun a ha => sum_congr rfl (fun t ht => entry a ha t ht))
      _ = _ := by simp [cm]; ring
  have lower : (H.card:ℝ)^6 ≤ ∑ a, ∑ t, F a t := by
    rw [←box]
    calc
      _ ≤ ∑ a∈H, ∑ t, F a t := sum_le_sum fun a _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => sq_nonneg _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ =>
        sum_nonneg (fun t _ => sq_nonneg _))
  have upper := lower.trans incidence_variance
  have pos : 0 < (H.card:ℝ) := by
    by_contra! he
    have hz : (H.card:ℝ)=0 := le_antisymm he (Nat.cast_nonneg _)
    have nn := pow_nonneg (Nat.cast_nonneg p : 0 ≤ (p:ℝ)) 3
    rw [hz] at large
    linarith
  have := mul_lt_mul_of_pos_right large (sq_pos_of_pos pos)
  linarith

private theorem size_criterion (p h : ℕ) (size : p-1 ≤ 6*h) (hp : 1297 < p) :
    (p:ℝ)^3 < (h:ℝ)^4 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 217 ≤ h by omega)
  have bound : p ≤ 6*(217+d)+1 := by omega
  calc
    (p:ℝ)^3 ≤ (6*(217+(d:ℝ))+1)^3 := by gcongr; exact_mod_cast bound
    _ < ((217+d:ℕ):ℝ)^4 := by
      push_cast
      apply sub_pos.mp
      ring_nf
      positivity

/-- Every target at a prime greater than 1297 is a sum of exactly three
nonzero sixth powers. -/
theorem three_unit_sixths_of_large {p : ℕ} (hp : p.Prime) (large : 1297 < p) (n : ZMod p) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x^6+y^6+z^6=n := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  let H : Finset (ZMod p) := (univ.erase 0).image (fun x : ZMod p => x^6)
  have closed (u) (hu : u∈H) (v) (hv : v∈H) : u*v∈H := by
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hu
    obtain ⟨b,mb,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a*b,mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp ma).1 (mem_erase.mp mb).1,mem_univ _⟩,mul_pow ..⟩
  -- The polynomial fiber count adapts the fifth-power argument of @deepqntm
  -- in the original A401477.R1.H1 proof, using Mathlib's nthRoots bound.
  have size : p-1 ≤ 6*H.card := by
    have h := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ZMod p => x^6) (s := univ.erase 0) (t := H)
      (fun x hx => mem_image_of_mem _ hx) 6 (by
        intro y _
        calc
          _ ≤ (Polynomial.nthRoots 6 y).toFinset.card := by
            apply card_le_card
            intro x hx
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide)).mpr (mem_filter.mp hx).2)
          _ ≤ _ := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 y))
    simpa only [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] using h
  obtain ⟨u,hu,v,hv,w,hw,eq⟩ := three_sums_of_large H closed (size_criterion _ _ size large) n
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact ⟨x,y,z,(mem_erase.mp hx).1,(mem_erase.mp hy).1,(mem_erase.mp hz).1,eq⟩

end SixthGoodPrimes

namespace SixthResidues

open Polynomial

/-- Varying one nonsingular coordinate suffices to lift the same sum to every precision. -/
theorem nonsingular_sixth_lift {p x s n : ℕ} (hp : p.Prime) (h6 : p.Coprime 6)
    (hx : ¬p∣x) (start : x^6+s ≡ n [MOD p]) (k : ℕ) :
    ∃ y : ℕ, y ≡ x [MOD p] ∧ y^6+s ≡ n [MOD p^k] := by
  let N := n+p^(k+1)*(x^6+s)
  have Nhi : x^6+s ≤ N := by
    have := Nat.mul_le_mul_right (x^6+s) (pow_pos hp.pos (k+1))
    dsimp [N]; omega
  have same : N ≡ n [MOD p^k] := by
    change n+p^(k+1)*(x^6+s) ≡ n [MOD p^k]
    rw [pow_succ,mul_assoc]; simp
  have samep : N ≡ n [MOD p] := by
    change n+p^(k+1)*(x^6+s) ≡ n [MOD p]
    rw [pow_succ',mul_assoc]; simp
  obtain ⟨c,target⟩ := (Nat.modEq_iff_exists_eq_add Nhi).mp (start.trans samep.symm)
  let Q : Polynomial ℕ := C (15*x^4)*X^2 + C (20*x^3*p)*X^3 + C (15*x^2*p^2)*X^4 + C (6*x*p^3)*X^5 + C (p^4)*X^6
  let f := Nat.castRingHom (ZMod (p^k))
  let a := 6*x^5
  have cop : a.Coprime p := h6.symm.mul_left ((hp.coprime_iff_not_dvd.mpr hx).symm.pow_left 5)
  obtain ⟨z,eq⟩ := Local.permutation hp.pos cop k (Q.map f) c
  have ez : a*z.val+p*Q.eval z.val ≡ c [MOD p^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have ev := Polynomial.eval_map_apply (p:=Q) f z.val
    change ((Q.map f).eval (z.val:ZMod (p^k))) = (↑(Q.eval z.val):ZMod (p^k)) at ev
    have : NeZero (p^k) := ⟨(pow_pos hp.pos _).ne'⟩
    rw [ZMod.natCast_zmod_val] at ev
    simpa only [ZMod.natCast_zmod_val,←ev] using eq
  refine ⟨x+p*z.val,by simp,?_⟩
  have expand : (x+p*z.val)^6+s=(x^6+s)+p*(a*z.val+p*Q.eval z.val) := by simp [Q,a]; ring
  rw [expand]
  have step := (ez.mul_left p).add_left (x^6+s)
  rw [←target] at step
  exact step.trans same

/-- The prime-level test with a unit summand suffices at every prime-power precision. -/
theorem primitive_lifts {p r n : ℕ} (hp : p.Prime) (h6 : p.Coprime 6)
    :
    let Primitive (p r n : ℕ) : Prop :=
      ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p]
    let Soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Primitive p r n → ∀ k : ℕ, Soluble p r k n := by
  intro Primitive Soluble prim k
  obtain ⟨x,hx,xs,len,eq⟩ := prim
  obtain ⟨y,_,hy⟩ := nonsingular_sixth_lift hp h6 hx eq k
  exact ⟨y::xs,by simpa using len,by simpa using hy⟩

private theorem take_unit {p r k n : ℕ} {xs : List ℕ} (len : xs.length=r)
    (step : (xs.map (·^6)).sum ≡ n [MOD p^(k+6)]) (x : ℕ) (mem : x∈xs) (hx : ¬p∣x) :
    let Primitive (p r n : ℕ) : Prop :=
      ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p]
    Primitive p r n := by
  intro Primitive
  obtain ⟨left,right,parts⟩ := List.append_of_mem mem
  subst xs
  refine ⟨x,hx,left++right,?_,?_⟩
  · simpa [Nat.add_assoc] using len
  · have e := step.of_dvd (dvd_pow_self p (by omega : k+6≠0))
    simpa only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,Nat.add_comm,
      Nat.add_left_comm,Nat.add_assoc] using e

/-- At a good prime, each block with a unit summand lifts freely. Otherwise all
summands are divisible by p, and removal of p^6 lowers the precision by six. -/
theorem prime_block_test {p r k n : ℕ} (hp : p.Prime) (h6 : p.Coprime 6) :
    let Primitive (p r n : ℕ) : Prop :=
      ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p]
    let Soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    Soluble p r (k+6) n ↔ Primitive p r n ∨ p^6∣n ∧ Soluble p r k (n/p^6) := by
  intro Primitive Soluble
  constructor
  · rintro ⟨xs,len,eq⟩
    by_cases prim : Primitive p r n
    · exact Or.inl prim
    right
    have ds (x : ℕ) (hx : x∈xs) : p∣x := by
      by_contra miss
      exact prim (take_unit len eq x hx miss)
    let ys := xs.map (·/p)
    have inverse : ys.map (p*·) = xs := by
      rw [List.map_map,List.map_congr_left (g:=id) (by
        intro x hx
        exact Nat.mul_div_cancel' (ds x hx)),List.map_id]
    have recov := Local.scale ys p
    rw [inverse] at recov
    have div : p^6 ∣ n := (eq.dvd_iff (pow_dvd_pow p (by omega))).mp (recov ▸ dvd_mul_right _ _)
    refine ⟨div,ys,by simpa [ys] using len,?_⟩
    rw [recov,←Nat.mul_div_cancel' div,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]] at eq
    exact Nat.ModEq.mul_left_cancel' (pow_pos hp.pos 6).ne' eq
  · rintro (prim|⟨div,ys,len,eq⟩)
    · exact primitive_lifts hp h6 prim _
    refine ⟨ys.map (p*·),by simpa using len,?_⟩
    rw [Local.scale,show p^(k+6)=p^6*p^k by rw [pow_add,mul_comm]]
    have cancel : p^6*(n/p^6)=n := Nat.mul_div_cancel' div
    exact (eq.mul_left' (p^6)).trans (show p^6*(n/p^6) ≡ n [MOD p^6*p^k] by rw [cancel])

/-- Complete classification at a good prime for any number of summands. The
primitive residue can itself be zero modulo p if a nontrivial zero exists. -/
theorem all_powers_iff_primitive {p r n : ℕ} (hp : p.Prime) (h6 : p.Coprime 6) :
    let Primitive (p r n : ℕ) : Prop :=
      ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p]
    let Soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, Soluble p r k n) ↔ n=0 ∨ ∃ j v : ℕ, n=p^(6*j)*v ∧ Primitive p r v := by
  intro Primitive Soluble
  constructor
  · intro all
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases z : n=0
      · exact Or.inl z
      by_cases good : Primitive p r n
      · exact Or.inr ⟨0,n,by simp,good⟩
      have down (k : ℕ) := ((prime_block_test hp h6).mp (all (k+6))).resolve_left good
      have dd := (down 0).1
      have lt : n/p^6 < n := Nat.div_lt_self (by omega) (one_lt_pow₀ hp.one_lt (by decide))
      rcases ih (n/p^6) lt (fun k => (down k).2) with zero|⟨j,v,e,primitive⟩
      · have b := Nat.mul_div_cancel' dd; rw [zero,mul_zero] at b; exact Or.inl b.symm
      · refine Or.inr ⟨j+1,v,?_,primitive⟩
        calc
          n = p^6*(n/p^6) := (Nat.mul_div_cancel' dd).symm
          _ = _ := by rw [e,show 6*(j+1)=6+6*j by omega,pow_add]; ring
  · rintro (rfl|⟨j,v,rfl,primitive⟩) k
    · exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    obtain ⟨xs,len,eq⟩ := primitive_lifts hp h6 primitive k
    refine ⟨xs.map (p^j*·),by simpa using len,?_⟩
    rw [Local.scale,←pow_mul,mul_comm j]
    exact eq.mul_left _

/-- The distinguished-unit predicate may be tested using only representatives
below p. This is the form used by finite residue tables. -/
theorem primitive_residues_iff {p r n : ℕ} (hp : 0 < p) (hr : 0 < r) :
    let Primitive (p r n : ℕ) : Prop :=
      ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p]
    Primitive p r n ↔ ∃ x : ℕ, 0 < x ∧ x < p ∧ ∃ xs : List ℕ,
      xs.length=r-1 ∧ (∀ y∈xs, y<p) ∧ x^6+(xs.map (·^6)).sum ≡ n%p [MOD p] := by
  intro Primitive
  constructor
  · rintro ⟨x,hx,xs,len,eq⟩
    have pos : 0 < x%p := Nat.pos_of_ne_zero (fun h => hx (Nat.dvd_of_mod_eq_zero h))
    refine ⟨x%p,pos,Nat.mod_lt _ hp,xs.map (·%p),by simp; omega,?_,?_⟩
    · intro y hy
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact Nat.mod_lt _ hp
    · have e (ys : List ℕ) : ((ys.map (·%p)).map (·^6)).sum ≡ (ys.map (·^6)).sum [MOD p] := by
        induction ys with
        | nil => rfl
        | cons a ys ih => exact ((Nat.mod_modEq a p).pow 6).add ih
      exact ((((Nat.mod_modEq x p).pow 6).add (e xs)).trans eq).trans (Nat.mod_modEq n p).symm
  · rintro ⟨x,pos,lt,xs,len,_,eq⟩
    exact ⟨x,fun h => (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos h),xs,by omega,eq.trans (Nat.mod_modEq n p)⟩

/-- Testing prime divisors of the proposed order suffices to certify a generator. -/
private theorem generator {p g : ℕ} (hp : p.Prime) (hg : 0<g) (gp : g<p)
    (test : ∀ q : ℕ, q.Prime → q∣p-1 → g^((p-1)/q)%p≠1) :
    IsPrimitiveRoot (g:ZMod p) (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  have nonzero : (g:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun dv => (Nat.not_le_of_lt gp) (Nat.le_of_dvd hg dv)
  have one := ZMod.pow_card_sub_one_eq_one nonzero
  have div := orderOf_dvd_of_pow_eq_one one
  apply IsPrimitiveRoot.iff_orderOf.mpr
  let o := orderOf (g:ZMod p)
  change o=p-1
  obtain ⟨a,eq⟩ := div
  change p-1=o*a at eq
  by_contra ne
  have an : a≠1 := by rintro rfl; simp_all
  obtain ⟨q,hq,aDiv⟩ := Nat.exists_prime_and_dvd an
  obtain ⟨c,rfl⟩ := aDiv
  have divq : q∣p-1 := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_mul_right q c) o
  have quot : (p-1)/q=o*c := by
    rw [eq,show o*(q*c)=o*c*q by ring,Nat.mul_div_cancel _ hq.pos]
  have f : (g:ZMod p)^((p-1)/q)=1 := by
    rw [quot,pow_mul,show (g:ZMod p)^o=1 from pow_orderOf_eq_one _,one_pow]
  apply test q hq divq
  have mod : g^((p-1)/q) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using f)
  exact Eq.trans mod (Nat.mod_eq_of_lt hp.one_lt)

theorem cover_six_cosets {p g : ℕ} (hp : p.Prime) (hg : 0<g) (gp : g<p)
    (test : ∀ q : ℕ, q.Prime → q∣p-1 → g^((p-1)/q)%p≠1)
    (at_zero : ∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=0)
    (at_cosets : ∀ i : ℕ, i<6 → ∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=(g:ZMod p)^i)
    (n : ZMod p) : ∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : NeZero (p-1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  by_cases zero : n=0
  · rwa [zero]
  obtain ⟨k,_,rep⟩ := (generator hp hg gp test).eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zero)
  obtain ⟨x,y,z,hx,sum⟩ := at_cosets (k%6) (Nat.mod_lt _ (by decide))
  let t : ZMod p := (g:ZMod p)^(k/6)
  have gUnit : (g:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun dv => (Nat.not_le_of_lt gp) (Nat.le_of_dvd hg dv)
  refine ⟨t*x,t*y,t*z,mul_ne_zero (pow_ne_zero _ gUnit) hx,?_⟩
  calc
    (t*x)^6+(t*y)^6+(t*z)^6 = t^6*(x^6+y^6+z^6) := by ring
    _ = (g:ZMod p)^k := by rw [sum]; dsimp [t]; rw [←pow_mul,←pow_add]; congr 1; omega
    _ = n := rep

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- At ordinary primes below the incidence bound, a primitive root reduces the
table to zero and six consecutive powers. Homogeneity covers every other residue. -/
private theorem ordinary_three {p u : ℕ} (hp : p.Prime) (lo : 5≤p) (hi : p≤1297)
    (h7 : p≠7) (ordinary : p∉([13,19,31,67,79,139,223]:List ℕ)) :
    ∃ x : ℕ, 0<x ∧ x<p ∧ ∃ xs : List ℕ, xs.length=2 ∧ (∀ y∈xs, y<p) ∧
      x^6+(xs.map (·^6)).sum ≡ u [MOD p] := by
  let Cert := ℕ × ℕ × List (ℕ × ℕ × ℕ)
  let divisors (q : ℕ) := (List.range 37).flatMap (fun d =>
    if 0<d ∧ (q-1)%d=0 then [d,(q-1)/d] else [])
  let ok (v : Cert) : Bool :=
    let q := v.1
    let g := v.2.1
    0<g && g<q &&
      (divisors q).all (fun d => d≤1 || g^((q-1)/d)%q != 1) &&
      (List.range 7).all fun i =>
        let t := v.2.2[i]!
        0<t.1 && t.1<q && (t.1^6+t.2.1^6+t.2.2^6)%q == (if i=0 then 0 else g^(i-1)%q)
  have sound {q : ℕ} (v : Cert) (eq : v.1=q) (hq : q.Prime) (top : q≤1297) (good : ok v) (n : ZMod q) :
      ∃ x y z : ZMod q, x≠0 ∧ x^6+y^6+z^6=n := by
    subst q
    let q := v.1
    let g := v.2.1
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨⟨⟨pos,small⟩,divs⟩,wits⟩ := show
      ((0<g ∧ g<q) ∧ (divisors q).all (fun d => d≤1 || g^((q-1)/d)%q != 1)) ∧
      (List.range 7).all (fun i => let t := v.2.2[i]!
        0<t.1 && t.1<q && (t.1^6+t.2.1^6+t.2.2^6)%q == (if i=0 then 0 else g^(i-1)%q)) by
      simpa only [ok,Bool.and_eq_true,decide_eq_true_eq] using good
    have test (d : ℕ) (hd : d.Prime) (dv : d∣q-1) : g^((q-1)/d)%q≠1 := by
      let f := (q-1)/d
      have product : d*f=q-1 := Nat.mul_div_cancel' dv
      have pos : 0<f := Nat.pos_of_ne_zero (fun zero => by rw [zero,mul_zero] at product; have := hq.one_lt; omega)
      have low : d<37 ∨ f<37 := by
        by_contra! both
        have h := Nat.mul_le_mul both.1 both.2
        omega
      have mem : d ∈ divisors q := by
        apply List.mem_flatMap.mpr
        rcases low with lt|lt
        · exact ⟨d,List.mem_range.mpr lt,by simp [hd.pos,Nat.mod_eq_zero_of_dvd dv]⟩
        · have df : f∣q-1 := ⟨d,by rw [←product,Nat.mul_comm]⟩
          have quot : (q-1)/f=d := by rw [←product,Nat.mul_div_cancel _ pos]
          exact ⟨f,List.mem_range.mpr lt,by simp [pos,Nat.mod_eq_zero_of_dvd df,quot]⟩
      simpa [Nat.not_le_of_lt hd.one_lt] using List.all_eq_true.mp divs d mem
    have wit (i : ℕ) (bound : i<7) : ∃ x y z : ZMod q,
        x≠0 ∧ x^6+y^6+z^6=(if i=0 then 0 else (g:ZMod q)^(i-1)) := by
      let t := v.2.2[i]!
      have ck := List.all_eq_true.mp wits i (List.mem_range.mpr bound)
      change ((0<t.1 && t.1<q) && (t.1^6+t.2.1^6+t.2.2^6)%q == _) = true at ck
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ck
      refine ⟨t.1,t.2.1,t.2.2,?_,?_⟩
      · rw [Ne,ZMod.natCast_eq_zero_iff]
        exact fun dv => (Nat.not_le_of_lt ck.1.2) (Nat.le_of_dvd ck.1.1 dv)
      · have congr : t.1^6+t.2.1^6+t.2.2^6 ≡ (if i=0 then 0 else g^(i-1)) [MOD q] := by
          by_cases e : i=0 <;> simpa [Nat.ModEq,e] using ck.2
        have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr congr
        split at * <;> push_cast at cast <;> exact cast
    apply cover_six_cosets hq pos small test _ _ n
    · simpa using wit 0 (by decide)
    · intro i hi; simpa using wit (i+1) (by omega)
  let sieve : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
  have prime_pass : sieve.all (fun d => p==d || p%d != 0) := by
    apply List.all_eq_true.mpr
    intro d hd
    have two : 2≤d := List.all_eq_true.mp (show sieve.all (fun d => decide (2≤d)) by decide) d hd |> of_decide_eq_true
    by_cases v : d∣p
    · have ed := (hp.eq_one_or_self_of_dvd d v).resolve_left (by omega)
      simp [ed]
    · simp [show p%d≠0 from fun e => v (Nat.dvd_of_mod_eq_zero e)]
  let part0 : List Cert := [
    (5,2,[(1,0,2),(1,0,0),(1,0,1),(1,2,2),(1,1,1),(1,0,0),(1,0,1)]),
    (11,2,[(1,1,2),(1,0,0),(1,0,1),(1,0,3),(1,2,2),(1,0,4),(1,0,2)]),
    (17,3,[(1,0,4),(1,0,0),(1,0,5),(1,0,6),(1,0,7),(1,2,4),(1,0,8)]),
    (23,5,[(1,2,7),(1,0,0),(1,0,7),(1,0,1),(1,0,11),(1,0,9),(1,1,2)]),
    (29,2,[(1,0,12),(1,0,0),(1,0,1),(1,3,12),(1,0,4),(1,2,11),(1,1,1)]),
    (37,2,[(1,0,6),(1,0,0),(1,0,1),(3,3,3),(6,6,9),(1,3,3),(5,5,9)]),
    (41,6,[(1,0,9),(1,0,0),(1,0,15),(1,4,6),(1,0,10),(1,1,2),(1,1,20)]),
    (43,3,[(1,1,3),(1,0,0),(1,1,1),(1,5,10),(4,0,5),(1,2,5),(1,4,5)]),
    (47,5,[(1,5,8),(1,0,0),(1,0,21),(1,0,3),(1,3,20),(1,1,9),(1,1,5)]),
    (53,2,[(1,0,23),(1,0,0),(1,0,1),(1,3,6),(1,0,19),(1,0,4),(1,3,17)])]
  let part1 : List Cert := [
    (59,2,[(1,1,27),(1,0,0),(1,0,1),(1,0,7),(1,0,8),(1,0,14),(1,2,15)]),
    (61,2,[(1,0,11),(1,0,0),(1,0,1),(1,0,2),(1,7,8),(3,11,16),(1,3,12)]),
    (71,7,[(1,2,9),(1,0,0),(1,0,9),(1,0,34),(1,0,16),(1,0,14),(1,0,33)]),
    (73,5,[(1,0,3),(1,0,0),(1,1,5),(1,0,14),(1,14,21),(1,2,13),(1,6,13)]),
    (83,2,[(1,1,38),(1,0,0),(1,0,1),(1,0,29),(1,0,17),(1,3,34),(1,0,37)]),
    (89,3,[(1,0,34),(1,0,0),(1,0,4),(1,0,25),(1,1,21),(1,0,7),(1,0,2)]),
    (97,5,[(1,0,6),(1,0,0),(1,4,20),(1,15,15),(1,0,10),(1,2,9),(1,5,15)]),
    (101,2,[(1,0,10),(1,0,0),(1,0,1),(1,3,29),(1,4,21),(1,1,39),(1,0,22)]),
    (103,5,[(1,4,7),(1,0,0),(1,12,30),(1,1,7),(1,3,19),(1,4,14),(1,0,17)]),
    (107,2,[(1,1,23),(1,0,0),(1,0,1),(1,0,5),(1,3,18),(1,1,19),(1,1,4)])]
  let part2 : List Cert := [
    (109,6,[(1,0,8),(1,0,0),(1,1,6),(1,1,10),(1,1,20),(2,8,10),(1,4,18)]),
    (113,3,[(1,0,15),(1,0,0),(1,0,9),(1,1,14),(1,0,19),(1,2,7),(1,0,7)]),
    (127,3,[(1,3,4),(1,0,0),(1,0,10),(1,0,16),(1,1,29),(1,2,8),(1,16,24)]),
    (131,2,[(1,8,25),(1,0,0),(1,0,1),(1,0,35),(1,0,36),(1,0,33),(1,6,7)]),
    (137,3,[(1,0,37),(1,0,0),(1,1,1),(1,0,31),(1,1,13),(1,2,14),(1,9,17)]),
    (149,2,[(1,5,6),(1,0,0),(1,0,1),(1,2,7),(1,7,23),(1,2,11),(1,1,20)]),
    (151,6,[(1,2,30),(1,0,0),(1,5,21),(1,16,26),(1,0,2),(1,1,30),(2,10,21)]),
    (157,5,[(1,0,22),(1,0,0),(1,0,21),(1,5,33),(1,17,20),(1,0,9),(1,0,32)]),
    (163,2,[(1,3,21),(1,0,0),(1,0,1),(1,7,8),(1,1,19),(1,5,6),(1,9,27)]),
    (167,5,[(1,11,34),(1,0,0),(1,0,10),(1,0,12),(1,3,6),(1,3,16),(1,3,17)])]
  let part3 : List Cert := [
    (173,2,[(1,3,23),(1,0,0),(1,0,1),(1,6,14),(1,9,16),(1,0,28),(1,5,35)]),
    (179,2,[(1,1,11),(1,0,0),(1,0,1),(1,3,9),(1,6,24),(1,8,10),(1,0,36)]),
    (181,2,[(1,0,7),(1,0,0),(1,0,1),(1,5,27),(1,6,32),(1,4,13),(1,8,10)]),
    (191,19,[(1,3,40),(1,0,0),(1,7,31),(1,0,28),(1,7,32),(1,15,27),(1,15,26)]),
    (193,5,[(1,3,20),(1,0,0),(1,14,33),(1,0,17),(1,0,22),(1,7,38),(1,8,40)]),
    (197,2,[(1,0,14),(1,0,0),(1,0,1),(1,3,5),(1,0,38),(1,13,22),(1,2,6)]),
    (199,3,[(1,19,21),(1,0,0),(1,1,1),(1,0,20),(1,1,10),(1,7,7),(1,5,18)]),
    (211,2,[(1,4,12),(1,0,0),(1,0,1),(1,5,36),(1,3,7),(1,8,38),(1,10,26)]),
    (227,2,[(1,9,31),(1,0,0),(1,0,1),(1,6,23),(1,3,8),(1,5,11),(1,11,17)]),
    (229,6,[(1,0,18),(1,0,0),(1,14,16),(1,4,25),(1,7,26),(1,3,28),(1,0,16)])]
  let part4 : List Cert := [
    (233,3,[(1,11,28),(1,0,0),(1,0,32),(1,1,22),(1,0,20),(1,29,39),(1,0,35)]),
    (239,7,[(1,23,35),(1,0,0),(1,0,23),(1,4,21),(1,1,20),(1,0,24),(1,1,40)]),
    (241,7,[(1,0,4),(1,0,0),(1,0,3),(1,0,26),(1,13,20),(1,5,19),(1,0,8)]),
    (251,6,[(1,16,16),(1,0,0),(1,2,22),(1,7,23),(1,6,15),(1,2,3),(1,0,15)]),
    (257,3,[(1,0,16),(1,0,0),(1,1,1),(1,3,33),(1,9,20),(1,7,35),(1,0,22)]),
    (263,5,[(1,6,33),(1,0,0),(1,2,3),(1,11,30),(1,3,26),(1,6,11),(1,10,33)]),
    (269,2,[(1,4,28),(1,0,0),(1,0,1),(1,4,26),(1,4,40),(1,3,34),(1,1,29)]),
    (271,6,[(1,13,23),(1,0,0),(1,5,18),(1,0,7),(1,3,13),(1,15,32),(1,0,3)]),
    (277,5,[(1,0,35),(1,0,0),(2,0,4),(1,9,11),(2,4,6),(1,1,34),(1,1,32)]),
    (281,3,[(1,4,33),(1,0,0),(1,0,20),(1,19,37),(1,1,31),(1,1,32),(1,5,13)])]
  let part5 : List Cert := [
    (283,3,[(1,1,27),(1,0,0),(1,1,1),(1,12,34),(1,15,24),(1,2,33),(1,6,27)]),
    (293,2,[(1,3,33),(1,0,0),(1,0,1),(1,2,9),(1,1,34),(1,4,12),(1,10,21)]),
    (307,5,[(2,5,5),(1,0,0),(1,0,15),(1,0,9),(1,4,39),(3,10,12),(1,0,14)]),
    (311,17,[(1,12,17),(1,0,0),(1,6,16),(1,6,8),(1,13,28),(1,20,34),(1,6,10)]),
    (313,10,[(1,0,25),(1,0,0),(1,1,14),(1,2,23),(1,11,18),(1,5,14),(1,1,30)]),
    (317,2,[(1,9,13),(1,0,0),(1,0,1),(1,5,19),(1,10,33),(1,0,39),(1,13,15)]),
    (331,3,[(1,2,39),(1,0,0),(1,1,1),(1,4,27),(2,7,16),(1,9,36),(1,4,40)]),
    (337,10,[(1,3,17),(1,0,0),(1,1,16),(1,4,35),(1,6,32),(1,0,40),(1,8,11)]),
    (347,2,[(1,4,26),(1,0,0),(1,0,1),(1,0,15),(1,13,19),(1,1,20),(1,9,27)]),
    (349,2,[(1,0,24),(1,0,0),(1,0,1),(1,25,36),(1,28,28),(1,12,30),(1,0,3)])]
  let part6 : List Cert := [
    (353,3,[(1,5,31),(1,0,0),(1,1,1),(1,9,16),(1,11,33),(2,6,12),(1,6,21)]),
    (359,7,[(1,5,29),(1,0,0),(1,16,28),(1,27,38),(1,15,16),(1,3,39),(1,0,33)]),
    (367,6,[(1,27,34),(1,0,0),(1,29,30),(1,2,20),(1,2,19),(1,12,38),(2,29,30)]),
    (373,2,[(2,0,27),(1,0,0),(1,0,1),(1,22,31),(1,9,40),(1,2,15),(1,0,6)]),
    (379,2,[(2,9,19),(1,0,0),(1,0,1),(1,4,33),(1,1,18),(1,8,31),(1,1,35)]),
    (383,5,[(1,4,12),(1,0,0),(1,11,39),(1,2,34),(2,3,30),(1,17,30),(1,14,36)]),
    (389,2,[(2,4,17),(1,0,0),(1,0,1),(1,3,14),(1,7,34),(1,2,3),(1,6,11)]),
    (397,5,[(1,2,3),(1,0,0),(1,8,22),(2,6,26),(1,0,8),(1,1,21),(2,5,40)]),
    (401,3,[(1,0,20),(1,0,0),(1,1,1),(1,4,23),(1,29,31),(2,2,27),(1,1,21)]),
    (409,21,[(2,0,25),(1,0,0),(1,10,17),(1,1,6),(1,24,36),(1,17,24),(2,5,20)])]
  let part7 : List Cert := [
    (419,2,[(1,8,9),(1,0,0),(1,0,1),(1,9,32),(1,12,17),(2,22,33),(2,6,36)]),
    (421,2,[(1,0,29),(1,0,0),(1,0,1),(1,5,17),(1,0,37),(1,2,14),(1,14,23)]),
    (431,7,[(2,25,38),(1,0,0),(1,13,14),(2,3,31),(1,32,35),(1,1,25),(1,5,23)]),
    (433,5,[(1,1,19),(1,0,0),(1,0,33),(2,19,29),(2,3,16),(1,2,15),(2,11,38)]),
    (439,15,[(2,14,37),(1,0,0),(1,6,15),(1,16,29),(1,20,27),(1,4,25),(1,8,39)]),
    (443,2,[(1,10,40),(1,0,0),(1,0,1),(1,24,31),(1,3,12),(2,2,8),(1,7,28)]),
    (449,3,[(1,4,15),(1,0,0),(1,1,1),(1,0,30),(1,1,18),(1,4,18),(1,20,36)]),
    (457,13,[(1,0,18),(1,0,0),(2,9,18),(1,10,10),(1,13,36),(1,8,40),(1,3,36)]),
    (461,2,[(1,9,10),(1,0,0),(1,0,1),(1,6,9),(1,25,39),(1,2,5),(1,1,23)]),
    (463,3,[(1,8,32),(1,0,0),(1,1,1),(1,17,30),(1,4,12),(2,6,40),(2,3,32)])]
  let part8 : List Cert := [
    (467,2,[(1,12,32),(1,0,0),(1,0,1),(1,7,24),(2,16,21),(1,16,16),(1,1,25)]),
    (479,13,[(1,5,39),(1,0,0),(1,3,16),(1,5,18),(1,0,17),(1,7,15),(1,10,11)]),
    (487,3,[(1,11,18),(1,0,0),(1,1,1),(2,5,6),(1,1,37),(2,14,26),(1,0,3)]),
    (491,2,[(1,1,33),(1,0,0),(1,0,1),(2,17,40),(1,17,33),(1,29,39),(1,11,33)]),
    (499,7,[(1,6,6),(1,0,0),(1,0,9),(1,35,35),(1,21,26),(2,3,11),(2,15,38)]),
    (503,5,[(1,8,31),(1,0,0),(1,28,32),(1,7,40),(1,10,30),(1,17,38),(1,25,30)]),
    (509,2,[(1,5,28),(1,0,0),(1,0,1),(1,12,29),(1,9,13),(2,3,11),(1,10,32)]),
    (521,3,[(1,16,25),(1,0,0),(1,0,15),(1,14,35),(1,1,25),(1,35,40),(1,8,11)]),
    (523,2,[(1,2,5),(1,0,0),(1,0,1),(1,2,19),(1,13,18),(1,7,25),(1,2,20)]),
    (541,2,[(1,15,36),(1,0,0),(1,0,1),(2,12,40),(1,0,13),(1,0,34),(1,5,18)])]
  let part9 : List Cert := [
    (547,2,[(1,2,37),(1,0,0),(1,0,1),(3,12,12),(1,11,16),(1,16,34),(1,4,18)]),
    (557,2,[(2,5,12),(1,0,0),(1,0,1),(1,5,17),(1,0,34),(1,4,21),(1,8,26)]),
    (563,2,[(1,1,38),(1,0,0),(1,0,1),(2,6,30),(1,7,28),(1,3,20),(2,27,32)]),
    (569,3,[(1,1,6),(1,0,0),(1,1,1),(1,7,34),(1,3,7),(2,8,21),(1,1,31)]),
    (571,3,[(3,11,16),(1,0,0),(1,1,1),(1,22,36),(1,3,25),(3,8,25),(1,16,36)]),
    (577,5,[(1,0,24),(1,0,0),(2,0,7),(1,0,9),(3,8,16),(1,1,5),(1,11,15)]),
    (587,2,[(1,6,38),(1,0,0),(1,0,1),(2,18,36),(2,25,32),(1,20,34),(1,17,27)]),
    (593,3,[(1,25,29),(1,0,0),(1,1,1),(2,0,4),(1,2,23),(1,4,26),(1,28,28)]),
    (599,7,[(2,3,18),(1,0,0),(1,4,21),(2,5,6),(2,5,30),(1,7,37),(1,18,30)]),
    (601,7,[(1,0,5),(1,0,0),(1,14,29),(2,6,17),(3,5,12),(1,33,40),(1,18,35)])]
  let part10 : List Cert := [
    (607,3,[(1,10,11),(1,0,0),(1,1,1),(1,7,35),(2,25,33),(2,6,32),(2,7,28)]),
    (613,2,[(1,0,35),(1,0,0),(1,0,1),(1,4,27),(1,2,26),(1,20,34),(1,4,24)]),
    (617,3,[(2,3,20),(1,0,0),(1,1,1),(1,10,39),(1,10,24),(2,12,23),(1,12,34)]),
    (619,2,[(1,9,35),(1,0,0),(1,0,1),(1,8,10),(1,4,40),(2,12,19),(1,0,18)]),
    (631,3,[(1,10,23),(1,0,0),(1,1,1),(2,31,31),(1,1,39),(3,6,28),(1,21,37)]),
    (641,3,[(1,5,33),(1,0,0),(1,1,1),(1,4,33),(1,7,21),(1,0,31),(1,1,5)]),
    (643,11,[(1,1,35),(1,0,0),(2,17,25),(1,16,16),(1,2,7),(1,10,31),(1,38,38)]),
    (647,5,[(3,4,25),(1,0,0),(1,2,17),(1,20,39),(1,0,27),(1,3,7),(4,4,8)]),
    (653,2,[(1,15,36),(1,0,0),(1,0,1),(1,19,27),(2,8,36),(1,24,35),(3,13,20)]),
    (659,2,[(1,1,40),(1,0,0),(1,0,1),(1,20,23),(1,16,22),(2,4,15),(1,8,11)])]
  let part11 : List Cert := [
    (661,2,[(4,34,37),(1,0,0),(1,0,1),(7,8,30),(2,0,24),(2,14,19),(3,3,22)]),
    (673,5,[(1,0,16),(1,0,0),(1,22,31),(1,7,18),(2,5,24),(2,9,23),(1,34,34)]),
    (677,2,[(1,0,26),(1,0,0),(1,0,1),(3,6,31),(1,1,22),(1,22,31),(3,28,30)]),
    (683,5,[(1,1,4),(1,0,0),(1,0,16),(1,19,36),(3,6,38),(1,14,34),(1,13,33)]),
    (691,3,[(1,10,37),(1,0,0),(1,1,1),(2,10,18),(1,1,33),(1,0,26),(1,12,40)]),
    (701,2,[(2,6,33),(1,0,0),(1,0,1),(1,27,38),(2,9,24),(1,7,11),(1,15,39)]),
    (709,2,[(1,5,29),(1,0,0),(1,0,1),(5,18,36),(2,14,20),(1,5,20),(1,6,22)]),
    (719,11,[(1,16,18),(1,0,0),(1,0,3),(1,9,17),(4,11,32),(1,0,23),(2,3,6)]),
    (727,5,[(1,2,34),(1,0,0),(1,0,9),(1,1,30),(1,4,26),(2,16,35),(1,9,25)]),
    (733,6,[(2,0,27),(1,0,0),(1,1,13),(1,6,18),(1,11,25),(4,5,11),(2,39,40)])]
  let part12 : List Cert := [
    (739,3,[(1,1,21),(1,0,0),(1,1,1),(1,29,29),(2,9,38),(1,4,15),(1,2,11)]),
    (743,5,[(1,6,26),(1,0,0),(1,16,17),(1,5,40),(2,8,9),(2,3,32),(1,0,26)]),
    (751,3,[(6,19,34),(1,0,0),(1,1,1),(1,0,12),(1,6,22),(1,22,38),(1,6,38)]),
    (757,2,[(1,3,9),(1,0,0),(1,0,1),(1,0,10),(1,20,34),(3,13,17),(2,4,14)]),
    (761,6,[(1,0,39),(1,0,0),(1,9,32),(1,22,39),(1,29,31),(1,11,12),(1,16,27)]),
    (769,11,[(1,0,19),(1,0,0),(3,6,30),(1,13,24),(1,14,30),(1,26,31),(2,9,37)]),
    (773,2,[(1,7,27),(1,0,0),(1,0,1),(1,4,40),(1,9,9),(1,11,25),(2,8,17)]),
    (787,2,[(4,13,24),(1,0,0),(1,0,1),(3,9,25),(1,4,25),(1,3,8),(1,6,19)]),
    (797,2,[(1,6,16),(1,0,0),(1,0,1),(4,12,35),(1,11,13),(2,16,27),(1,3,37)]),
    (809,3,[(1,2,26),(1,0,0),(1,1,1),(1,35,35),(2,8,26),(1,10,35),(1,7,37)])]
  let part13 : List Cert := [
    (811,3,[(1,2,20),(1,0,0),(1,1,1),(1,2,36),(2,5,24),(2,9,28),(1,15,27)]),
    (821,2,[(1,18,38),(1,0,0),(1,0,1),(2,6,16),(1,0,12),(1,20,28),(1,37,37)]),
    (823,3,[(5,14,18),(1,0,0),(1,1,1),(1,0,36),(2,12,27),(1,26,27),(1,15,28)]),
    (827,2,[(1,10,34),(1,0,0),(1,0,1),(1,3,35),(1,9,30),(1,10,22),(1,6,12)]),
    (829,2,[(1,5,25),(1,0,0),(1,0,1),(1,2,36),(2,5,29),(1,2,4),(1,3,19)]),
    (839,11,[(1,28,31),(1,0,0),(2,9,11),(2,13,25),(1,4,24),(1,1,8),(1,1,22)]),
    (853,2,[(1,2,7),(1,0,0),(1,0,1),(1,12,19),(1,25,38),(1,34,38),(9,12,33)]),
    (857,3,[(1,8,20),(1,0,0),(1,1,1),(1,7,35),(2,8,28),(1,5,10),(2,0,25)]),
    (859,2,[(1,24,35),(1,0,0),(1,0,1),(2,0,25),(4,13,18),(2,11,38),(4,25,34)]),
    (863,5,[(1,21,35),(1,0,0),(1,0,12),(4,16,26),(1,20,39),(3,0,34),(1,12,18)])]
  let part14 : List Cert := [
    (877,2,[(1,19,21),(1,0,0),(1,0,1),(2,6,37),(1,13,16),(2,18,26),(1,16,29)]),
    (881,3,[(4,17,33),(1,0,0),(1,1,1),(1,9,13),(1,3,40),(1,5,29),(1,2,40)]),
    (883,2,[(1,17,28),(1,0,0),(1,0,1),(1,18,23),(2,4,11),(1,9,36),(1,18,29)]),
    (887,5,[(1,21,39),(1,0,0),(1,2,32),(1,0,23),(1,6,8),(1,15,37),(1,15,38)]),
    (907,2,[(6,17,29),(1,0,0),(1,0,1),(1,2,9),(3,14,30),(1,16,17),(2,6,36)]),
    (911,17,[(3,12,28),(1,0,0),(1,8,16),(2,4,24),(1,12,35),(3,18,34),(1,28,40)]),
    (919,7,[(2,29,39),(1,0,0),(1,5,25),(2,2,20),(1,25,34),(1,4,38),(1,23,29)]),
    (929,3,[(1,4,27),(1,0,0),(1,1,1),(2,6,23),(1,20,30),(1,7,29),(1,2,12)]),
    (937,5,[(3,26,37),(1,0,0),(1,15,39),(2,12,23),(2,0,18),(3,21,23),(2,27,37)]),
    (941,2,[(3,14,21),(1,0,0),(1,0,1),(1,31,31),(1,34,34),(1,7,24),(1,26,28)])]
  let part15 : List Cert := [
    (947,2,[(1,5,5),(1,0,0),(1,0,1),(1,2,14),(2,8,21),(4,4,30),(1,3,34)]),
    (953,3,[(1,9,20),(1,0,0),(1,1,1),(3,13,15),(1,12,30),(2,11,19),(1,15,26)]),
    (967,5,[(2,10,37),(1,0,0),(3,7,24),(1,6,31),(2,8,30),(2,8,14),(2,20,38)]),
    (971,6,[(2,13,13),(1,0,0),(2,6,26),(1,2,31),(1,3,11),(1,31,38),(1,18,31)]),
    (977,3,[(2,2,23),(1,0,0),(1,0,33),(9,30,37),(2,22,27),(1,22,25),(1,18,29)]),
    (983,5,[(5,24,29),(1,0,0),(1,0,17),(1,24,28),(1,15,38),(1,23,33),(1,2,32)]),
    (991,6,[(1,3,32),(1,0,0),(3,29,34),(1,18,34),(2,10,15),(2,30,37),(1,0,25)]),
    (997,7,[(2,7,8),(1,0,0),(1,7,7),(2,12,35),(1,13,24),(1,31,31),(3,8,21)]),
    (1009,11,[(1,6,11),(1,0,0),(8,13,23),(1,4,4),(2,8,23),(1,4,23),(1,17,32)]),
    (1013,3,[(1,13,19),(1,0,0),(1,1,1),(2,11,23),(2,9,33),(3,9,18),(1,3,24)])]
  let part16 : List Cert := [
    (1019,2,[(2,9,29),(1,0,0),(1,0,1),(2,32,35),(1,5,20),(5,34,38),(1,10,19)]),
    (1021,10,[(1,7,34),(1,0,0),(1,4,27),(1,17,39),(3,22,37),(3,17,26),(1,9,10)]),
    (1031,14,[(3,28,37),(1,0,0),(1,7,40),(2,4,5),(1,8,34),(3,3,35),(1,6,34)]),
    (1033,5,[(1,0,14),(1,0,0),(1,19,24),(2,14,19),(2,6,22),(3,22,33),(1,8,16)]),
    (1039,3,[(3,7,15),(1,0,0),(1,1,1),(1,4,15),(1,0,28),(1,5,5),(1,0,7)]),
    (1049,3,[(2,9,36),(1,0,0),(1,1,1),(2,2,21),(1,2,26),(1,1,17),(1,5,24)]),
    (1051,7,[(2,19,19),(1,0,0),(2,27,30),(1,18,32),(2,3,26),(1,4,20),(1,14,27)]),
    (1061,2,[(1,30,35),(1,0,0),(1,0,1),(2,14,26),(2,2,9),(1,2,40),(1,5,26)]),
    (1063,3,[(2,4,21),(1,0,0),(1,1,1),(1,7,25),(1,1,24),(2,0,12),(3,0,38)]),
    (1069,6,[(1,0,34),(1,0,0),(3,22,29),(3,9,11),(3,20,33),(7,29,33),(1,2,11)])]
  let part17 : List Cert := [
    (1087,3,[(2,5,29),(1,0,0),(1,1,1),(1,0,33),(2,0,32),(5,18,24),(3,9,36)]),
    (1091,2,[(1,14,14),(1,0,0),(1,0,1),(1,26,40),(1,28,38),(6,23,33),(1,4,18)]),
    (1093,5,[(1,5,39),(1,0,0),(1,10,38),(3,10,32),(2,24,32),(3,12,40),(1,4,13)]),
    (1097,3,[(1,27,32),(1,0,0),(1,1,1),(1,14,37),(1,22,40),(2,17,18),(2,19,34)]),
    (1103,5,[(1,6,26),(1,0,0),(1,32,32),(3,0,25),(1,17,37),(4,20,35),(1,22,39)]),
    (1109,2,[(1,17,31),(1,0,0),(1,0,1),(1,12,12),(2,12,21),(1,12,37),(1,25,27)]),
    (1117,2,[(1,0,11),(1,0,0),(1,0,1),(1,0,30),(2,3,38),(3,24,26),(1,22,40)]),
    (1123,2,[(4,6,23),(1,0,0),(1,0,1),(1,22,25),(8,12,16),(1,12,27),(1,3,25)]),
    (1129,11,[(1,4,40),(1,0,0),(2,4,6),(3,15,20),(1,16,26),(1,3,28),(3,22,26)]),
    (1151,17,[(1,4,21),(1,0,0),(2,10,11),(1,5,36),(2,19,30),(1,8,10),(1,22,23)])]
  let part18 : List Cert := [
    (1153,5,[(2,6,11),(1,0,0),(2,2,18),(2,26,26),(1,9,21),(3,5,8),(8,31,34)]),
    (1163,5,[(3,21,32),(1,0,0),(1,28,35),(1,6,36),(1,40,40),(1,11,11),(3,24,28)]),
    (1171,2,[(1,20,37),(1,0,0),(1,0,1),(2,12,14),(1,1,14),(3,20,38),(1,21,38)]),
    (1181,7,[(3,29,33),(1,0,0),(1,25,26),(1,24,30),(2,7,7),(1,17,36),(1,0,5)]),
    (1187,2,[(2,17,36),(1,0,0),(1,0,1),(3,6,33),(4,27,28),(1,6,25),(2,5,39)]),
    (1193,3,[(1,14,29),(1,0,0),(1,1,1),(1,32,36),(1,20,27),(2,8,25),(5,10,15)]),
    (1201,11,[(3,20,26),(1,0,0),(2,11,36),(1,27,35),(10,22,28),(1,3,22),(3,9,13)]),
    (1213,2,[(5,7,23),(1,0,0),(1,0,1),(1,5,9),(8,16,29),(1,32,37),(1,3,35)]),
    (1217,3,[(1,12,22),(1,0,0),(1,1,1),(1,3,38),(1,2,30),(1,7,21),(1,21,32)]),
    (1223,5,[(1,8,21),(1,0,0),(1,4,21),(6,14,39),(4,15,34),(2,22,34),(2,22,29)])]
  let part19 : List Cert := [
    (1229,2,[(1,21,37),(1,0,0),(1,0,1),(1,4,10),(1,1,39),(1,5,8),(2,29,33)]),
    (1231,3,[(1,6,17),(1,0,0),(1,1,1),(1,17,37),(2,21,24),(1,3,28),(1,17,17)]),
    (1237,2,[(3,23,25),(1,0,0),(1,0,1),(3,26,35),(1,34,39),(1,10,27),(5,13,38)]),
    (1249,7,[(1,0,34),(1,0,0),(3,3,19),(5,23,34),(3,8,39),(7,15,35),(2,23,25)]),
    (1259,2,[(1,25,33),(1,0,0),(1,0,1),(1,17,26),(3,5,17),(1,17,20),(1,6,29)]),
    (1277,2,[(3,5,21),(1,0,0),(1,0,1),(3,0,29),(2,6,26),(4,6,14),(3,22,27)]),
    (1279,3,[(1,11,35),(1,0,0),(1,1,1),(1,20,39),(4,9,22),(2,10,28),(1,15,22)]),
    (1283,2,[(2,3,17),(1,0,0),(1,0,1),(3,9,9),(1,25,33),(1,20,35),(1,18,21)]),
    (1289,6,[(1,15,37),(1,0,0),(2,7,16),(4,22,36),(3,15,17),(1,18,39),(1,9,32)]),
    (1291,2,[(4,16,35),(1,0,0),(1,0,1),(2,6,13),(1,6,21),(2,21,36),(1,13,34)])]
  let part20 : List Cert := [
    (1297,10,[(1,0,36),(1,0,0),(1,8,11),(8,8,19),(2,3,26),(1,1,7),(1,19,28)])]
  have valid0 : part0.all ok := by
    dsimp only [part0,Cert,ok,divisors]
    decide +kernel
  have valid1 : part1.all ok := by
    dsimp only [part1,Cert,ok,divisors]
    decide +kernel
  have valid2 : part2.all ok := by
    dsimp only [part2,Cert,ok,divisors]
    decide +kernel
  have valid3 : part3.all ok := by
    dsimp only [part3,Cert,ok,divisors]
    decide +kernel
  have valid4 : part4.all ok := by
    dsimp only [part4,Cert,ok,divisors]
    decide +kernel
  have valid5 : part5.all ok := by
    dsimp only [part5,Cert,ok,divisors]
    decide +kernel
  have valid6 : part6.all ok := by
    dsimp only [part6,Cert,ok,divisors]
    decide +kernel
  have valid7 : part7.all ok := by
    dsimp only [part7,Cert,ok,divisors]
    decide +kernel
  have valid8 : part8.all ok := by
    dsimp only [part8,Cert,ok,divisors]
    decide +kernel
  have valid9 : part9.all ok := by
    dsimp only [part9,Cert,ok,divisors]
    decide +kernel
  have valid10 : part10.all ok := by
    dsimp only [part10,Cert,ok,divisors]
    decide +kernel
  have valid11 : part11.all ok := by
    dsimp only [part11,Cert,ok,divisors]
    decide +kernel
  have valid12 : part12.all ok := by
    dsimp only [part12,Cert,ok,divisors]
    decide +kernel
  have valid13 : part13.all ok := by
    dsimp only [part13,Cert,ok,divisors]
    decide +kernel
  have valid14 : part14.all ok := by
    dsimp only [part14,Cert,ok,divisors]
    decide +kernel
  have valid15 : part15.all ok := by
    dsimp only [part15,Cert,ok,divisors]
    decide +kernel
  have valid16 : part16.all ok := by
    dsimp only [part16,Cert,ok,divisors]
    decide +kernel
  have valid17 : part17.all ok := by
    dsimp only [part17,Cert,ok,divisors]
    decide +kernel
  have valid18 : part18.all ok := by
    dsimp only [part18,Cert,ok,divisors]
    decide +kernel
  have valid19 : part19.all ok := by
    dsimp only [part19,Cert,ok,divisors]
    decide +kernel
  have valid20 : part20.all ok := by
    dsimp only [part20,Cert,ok,divisors]
    decide +kernel
  let rows := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20
  have checked : rows.all ok := by
    simp only [rows,List.all_append,valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,valid12,valid13,valid14,valid15,valid16,valid17,valid18,valid19,valid20,Bool.and_self]
  have covers : rows.map Prod.fst = (List.range 1298).filter (fun q =>
      sieve.all (fun d => q==d || q%d != 0) && decide (5≤q) && decide (q≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains q) := by
    dsimp only [rows,Cert,sieve,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20]
    decide +kernel
  have member : p∈rows.map Prod.fst := by
    rw [covers]
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega),by simp [prime_pass,lo,h7,ordinary]⟩
  obtain ⟨entry,has,e⟩ := List.mem_map.mp member
  obtain ⟨x,y,z,nz,sum⟩ := sound entry e hp hi (List.all_eq_true.mp checked entry has) (u:ZMod p)
  have : NeZero p := ⟨hp.ne_zero⟩
  have xpos : 0<x.val := Nat.pos_of_ne_zero (fun e => nz ((ZMod.val_eq_zero x).mp e))
  refine ⟨x.val,xpos,ZMod.val_lt _,[y.val,z.val],rfl,by simp [ZMod.val_lt],?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [add_assoc] using sum

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
/-- Each mask records the sums obtained after adding a summand. The kernel checks every transition from the preceding mask. -/
private theorem sixth_special_check (t q : ℕ) (L : List ℕ) (v : ℕ) :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    let Cert := ℕ × List ℕ × ℕ

    let stepsOK (p cap : ℕ) (L : List ℕ) (t : ℕ) : Bool :=
      (L[0]! == 1) && (List.range t).all (fun j => L[j+1]! == extend p L[j]! (List.range cap))

    let primitiveOK (row : Cert) (cap t : ℕ) : Bool :=
      stepsOK row.1 cap row.2.1 t &&
        (row.2.2 == extend row.1 row.2.1[t]! ((List.range cap).drop 1))

    let specialOK (t : ℕ) (row : Cert) : Bool :=
      primitiveOK row row.1 t &&
        ((List.range row.1).filter (fun u => !attainable row.1 t row.2.2 u) == exceptions (t+1) row.1)
    specialOK t (q, L, v) = true → misses q t = exceptions (t+1) q := by
  intro exceptions extend powers primitive attainable misses Cert stepsOK primitiveOK specialOK ck
  have steps_sound {q cap t : ℕ} {L : List ℕ} (ck : stepsOK q cap L t) :
      powers q cap t = L[t]! := by
    have info := Bool.and_eq_true_iff.mp ck
    have step := List.all_eq_true.mp info.2
    have go (k : ℕ) (hk : k ≤ t) : powers q cap k = L[k]! := by
      induction k with
      | zero => exact (beq_iff_eq.mp info.1).symm
      | succ k ih =>
        change extend q (powers q cap k) (List.range cap) = L[k+1]!
        rw [ih (by omega)]
        exact (beq_iff_eq.mp (step k (List.mem_range.mpr (by omega)))).symm
    exact go t le_rfl

  have primitive_sound (row : Cert) (cap t : ℕ) (ck : primitiveOK row cap t) :
      primitive row.1 cap t = row.2.2 := by
    have halves := Bool.and_eq_true_iff.mp ck
    change extend row.1 (powers row.1 cap t) ((List.range cap).drop 1) = row.2.2
    rw [steps_sound halves.1]
    exact (beq_iff_eq.mp halves.2).symm

  have special_sound (t : ℕ) (row : Cert) (ck : specialOK t row) :
      misses row.1 t = exceptions (t+1) row.1 := by
    have halves := Bool.and_eq_true_iff.mp ck
    unfold misses
    rw [primitive_sound row _ _ halves.1]
    exact beq_iff_eq.mp halves.2

  exact special_sound t (q,L,v) ck

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_0 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 13 (j.val+2) = exceptions (j.val+3) 13 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 13 [0x1, 0x1003, 0x1003007] 0x100300700e
    decide +kernel
  · apply sixth_special_check 3 13 [0x1, 0x1003, 0x1003007, 0x100300700f] 0x100300700f01e
    decide +kernel
  · apply sixth_special_check 4 13 [0x1, 0x1003, 0x1003007, 0x100300700f, 0x100300700f01f] 0x100300700f01f03e
    decide +kernel
  · apply sixth_special_check 5 13 [0x1, 0x1003, 0x1003007, 0x100300700f, 0x100300700f01f, 0x100300700f01f03f] 0x100300700f01f03f07e
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_1 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 19 (j.val+2) = exceptions (j.val+3) 19 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 19 [0x1, 0x883, 0x445987] 0x222ecfb8e
    decide +kernel
  · apply sixth_special_check 3 19 [0x1, 0x883, 0x445987, 0x222ecfb8f] 0x111777fdff9e
    decide +kernel
  · apply sixth_special_check 4 19 [0x1, 0x883, 0x445987, 0x222ecfb8f, 0x111777fdff9f] 0x88bbbfffffffbe
    decide +kernel
  · apply sixth_special_check 5 19 [0x1, 0x883, 0x445987, 0x222ecfb8f, 0x111777fdff9f, 0x88bbbfffffffbf] 0x445ddfffffffffffe
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_2 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 31 (j.val+2) = exceptions (j.val+3) 31 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 31 [0x1, 0x10117, 0x10117177f] 0x10117177f7ffe
    decide +kernel
  · apply sixth_special_check 3 31 [0x1, 0x10117, 0x10117177f, 0x10117177f7fff] 0x10117177f7ffffffe
    decide +kernel
  · apply sixth_special_check 4 31 [0x1, 0x10117, 0x10117177f, 0x10117177f7fff, 0x10117177f7fffffff] 0x10117177f7ffffffffffe
    decide +kernel
  · apply sixth_special_check 5 31 [0x1, 0x10117, 0x10117177f, 0x10117177f7fff, 0x10117177f7fffffff, 0x10117177f7fffffffffff] 0x10117177f7ffffffffffffffe
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_3 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 67 (j.val+2) = exceptions (j.val+3) 67 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 67 [0x1, 0x1480001000340c203, 0x15a40014803dbf693d8c7d3f6f7c5c607] 0x15ed2015a43ffffb7fff7fffffffffff7ffffffffffcfce0e
    decide +kernel
  · apply sixth_special_check 3 67 [0x1, 0x1480001000340c203, 0x15a40014803dbf693d8c7d3f6f7c5c607, 0x15ed2015a43ffffb7fff7fffffffffff7ffffffffffcfce0f] 0x15ff6915ed3ffffffffffffffffffffffffffffffffffffffffffffffffdfde1e
    decide +kernel
  · apply sixth_special_check 4 67 [0x1, 0x1480001000340c203, 0x15a40014803dbf693d8c7d3f6f7c5c607, 0x15ed2015a43ffffb7fff7fffffffffff7ffffffffffcfce0f, 0x15ff6915ed3ffffffffffffffffffffffffffffffffffffffffffffffffdfde1f] 0x15fffb5dff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3e
    decide +kernel
  · apply sixth_special_check 5 67 [0x1, 0x1480001000340c203, 0x15a40014803dbf693d8c7d3f6f7c5c607, 0x15ed2015a43ffffb7fff7fffffffffff7ffffffffffcfce0f, 0x15ff6915ed3ffffffffffffffffffffffffffffffffffffffffffffffffdfde1f, 0x15fffb5dff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3f] 0x15ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7e
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_4 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 79 (j.val+2) = exceptions (j.val+3) 79 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 79 [0x1, 0xb4010404000640503, 0x5fd0b6d3d417fd3f5fd971ddd1f4fd0f07] 0x2fff5fffffdbfffffffffffffffffff7ffffffffff7fdff1f0e
    decide +kernel
  · apply sixth_special_check 3 79 [0x1, 0xb4010404000640503, 0x5fd0b6d3d417fd3f5fd971ddd1f4fd0f07, 0x2fff5fffffdbfffffffffffffffffff7ffffffffff7fdff1f0f] 0x17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f1e
    decide +kernel
  · apply sixth_special_check 4 79 [0x1, 0xb4010404000640503, 0x5fd0b6d3d417fd3f5fd971ddd1f4fd0f07, 0x2fff5fffffdbfffffffffffffffffff7ffffffffff7fdff1f0f, 0x17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f1f] 0xbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f3e
    decide +kernel
  · apply sixth_special_check 5 79 [0x1, 0xb4010404000640503, 0x5fd0b6d3d417fd3f5fd971ddd1f4fd0f07, 0x2fff5fffffdbfffffffffffffffffff7ffffffffff7fdff1f0f, 0x17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f1f, 0xbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f3f] 0x5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7e
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_5 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 139 (j.val+2) = exceptions (j.val+3) 139 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 139 [0x1, 0xa201104100801a0038290301400000043, 0x5544aa29b3551ffd3ff7fbefbbfdd7f3dffffffd7f3f6be1f7a7bc753c000010c7] 0x2aaadd55ffefbffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffdff7c000431ce
    decide +kernel
  · apply sixth_special_check 3 139 [0x1, 0xa201104100801a0038290301400000043, 0x5544aa29b3551ffd3ff7fbefbbfdd7f3dffffffd7f3f6be1f7a7bc753c000010c7, 0x2aaadd55ffefbffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffdff7c000431cf] 0x15557fbafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc010c73de
    decide +kernel
  · apply sixth_special_check 4 139 [0x1, 0xa201104100801a0038290301400000043, 0x5544aa29b3551ffd3ff7fbefbbfdd7f3dffffffd7f3f6be1f7a7bc753c000010c7, 0x2aaadd55ffefbffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffdff7c000431cf, 0x15557fbafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc010c73df] 0xaaabfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc431cf7fe
    decide +kernel
  · apply sixth_special_check 5 139 [0x1, 0xa201104100801a0038290301400000043, 0x5544aa29b3551ffd3ff7fbefbbfdd7f3dffffffd7f3f6be1f7a7bc753c000010c7, 0x2aaadd55ffefbffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffdff7c000431cf, 0x15557fbafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc010c73df, 0xaaabfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc431cf7ff] 0x5555ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc73dfffe
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_6 :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    ∀ j : Fin 4, misses 223 (j.val+2) = exceptions (j.val+3) 223 := by
  intro exceptions extend powers primitive attainable misses j
  fin_cases j
  · apply sixth_special_check 2 223 [0x1, 0x4003000000a10000001110189020400040015110202075003c197, 0x1000c007002841e3000454b73439bafbdf5ad57ffbb9ffefff167c3ff51fbfbf7757ffdfffdfbf6e7f777ffffff7affffff3ffdfff] 0x4003001c00f1078c3e7152dfdff7efffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe
    decide +kernel
  · apply sixth_special_check 3 223 [0x1, 0x4003000000a10000001110189020400040015110202075003c197, 0x1000c007002841e3000454b73439bafbdf5ad57ffbb9ffefff167c3ff51fbfbf7757ffdfffdfbf6e7f777ffffff7affffff3ffdfff, 0x4003001c00f1078c3e7152dfdff7efffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff] 0x1000c007003c41f30f9c7ef7f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
    decide +kernel
  · apply sixth_special_check 4 223 [0x1, 0x4003000000a10000001110189020400040015110202075003c197, 0x1000c007002841e3000454b73439bafbdf5ad57ffbb9ffefff167c3ff51fbfbf7757ffdfffdfbf6e7f777ffffff7affffff3ffdfff, 0x4003001c00f1078c3e7152dfdff7efffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1000c007003c41f30f9c7ef7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff] 0x4003001c00f107cc3f71fbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
    decide +kernel
  · apply sixth_special_check 5 223 [0x1, 0x4003000000a10000001110189020400040015110202075003c197, 0x1000c007002841e3000454b73439bafbdf5ad57ffbb9ffefff167c3ff51fbfbf7757ffdfffdfbf6e7f777ffffff7affffff3ffdfff, 0x4003001c00f1078c3e7152dfdff7efffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1000c007003c41f30f9c7ef7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x4003001c00f107cc3f71fbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff] 0x1000c007003c41f30fdc7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
    decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem sixth_special_catalog :
    let exceptions (r p : ℕ) : List ℕ :=
        match r,p with
        | 3,13 => [4,5,6,7,8,9]
        | 3,19 => [5,16,17]
        | 3,31 => [0,15,23,27,29,30]
        | 3,67 | 3,79 | 3,139 | 3,223 => [0]
        | 4,13 => [5,6,7,8]
        | 4,31 => [0]
        | 5,13 => [6,7]
        | _,_ => []
    let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
      xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

    let powers (p cap r : ℕ) : ℕ :=
      Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

    let primitive (p cap t : ℕ) : ℕ :=
      extend p (powers p cap t) ((List.range cap).drop 1)
    let attainable (p t bits u : ℕ) : Bool :=
      (List.range (t+1)).any fun k => bits.testBit (u+k*p)
    let misses (p t : ℕ) : List ℕ :=
      let bits := primitive p p t
      (List.range p).filter fun u => !attainable p t bits u
    let unusual : List ℕ := [13,19,31,67,79,139,223]
    unusual.all fun q => (List.range 4).all (fun t => misses q (t+2) == exceptions (t+3) q) := by
  intro exceptions extend powers primitive attainable misses unusual
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro j hj
  apply beq_iff_eq.mpr
  let j' : Fin 4 := ⟨j, List.mem_range.mp hj⟩
  simp only [unusual, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sixth_special_0 j'
  · exact sixth_special_1 j'
  · exact sixth_special_2 j'
  · exact sixth_special_3 j'
  · exact sixth_special_4 j'
  · exact sixth_special_5 j'
  · exact sixth_special_6 j'

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
/-- For three through six summands, the table lists exactly the residues lacking a representation with a unit coordinate at each tested prime. -/
theorem finite_exception_table {p r u : ℕ} (hp : p.Prime) (lo : 5≤p) (hi : p≤1297)
    (h7 : p≠7) (l : 3≤r) (h : r≤6) (hu : u<p) :
    let exceptions (r p : ℕ) : List ℕ :=
      match r,p with
      | 3,13 => [4,5,6,7,8,9]
      | 3,19 => [5,16,17]
      | 3,31 => [0,15,23,27,29,30]
      | 3,67 | 3,79 | 3,139 | 3,223 => [0]
      | 4,13 => [5,6,7,8]
      | 4,31 => [0]
      | 5,13 => [6,7]
      | _,_ => []
    (∃ x : ℕ, 0<x ∧ x<p ∧ ∃ xs : List ℕ, xs.length=r-1 ∧ (∀ y∈xs, y<p) ∧
      x^6+(xs.map (·^6)).sum ≡ u [MOD p]) ↔ u∉exceptions r p := by
  intro exceptions
  let extend (p b : ℕ) (xs : List ℕ) : ℕ :=
    xs.foldr (fun x s => (b <<< (x^6%p)) ||| s) 0

  let powers (p cap r : ℕ) : ℕ :=
    Nat.rec 1 (fun _ prev => extend p prev (List.range cap)) r

  let primitive (p cap t : ℕ) : ℕ :=
    extend p (powers p cap t) ((List.range cap).drop 1)

  have extend_spec {p b i : ℕ} (xs : List ℕ) :
      (extend p b xs).testBit i ↔ ∃ x ∈ xs, x^6%p ≤ i ∧ b.testBit (i-x^6%p) := by
    induction xs with
    | nil => simp [extend]
    | cons x xs ih =>
      change ((b <<< (x^6%p)) ||| extend p b xs).testBit i ↔ _
      simp [Nat.testBit_shiftLeft, ih]

  have powers_spec {p cap r i : ℕ} :
      (powers p cap r).testBit i ↔ ∃ xs : List ℕ, xs.length=r ∧ (∀ x∈xs, x<cap) ∧
        (xs.map (fun x => x^6%p)).sum=i := by
    induction r generalizing i with
    | zero =>
      change (1:ℕ).testBit i ↔ _
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl; exact ⟨[],rfl,by simp,rfl⟩
      · rintro ⟨xs,len,_,sm⟩
        obtain rfl := List.length_eq_zero_iff.mp len
        exact sm.symm
    | succ r ih =>
      change (extend p (powers p cap r) (List.range cap)).testBit i ↔ _
      rw [extend_spec]
      constructor
      · rintro ⟨x,hx,le,rest⟩
        obtain ⟨xs,len,bd,sm⟩ := ih.mp rest
        refine ⟨x::xs, by simp [len], by simpa using And.intro (List.mem_range.mp hx) bd, ?_⟩
        simp only [List.map_cons,List.sum_cons]; omega
      · rintro ⟨xs,len,bd,sm⟩
        cases xs with
        | nil => simp at len
        | cons x xs =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at len
          simp only [List.map_cons,List.sum_cons] at sm
          refine ⟨x,List.mem_range.mpr (bd x (by simp)),by omega,ih.mpr ?_⟩
          exact ⟨xs,len,fun y hy => bd y (by simp [hy]),by omega⟩

  have primitive_spec {p cap t i : ℕ} :
      (primitive p cap t).testBit i ↔ ∃ x : ℕ, 0<x ∧ x<cap ∧ ∃ xs : List ℕ,
        xs.length=t ∧ (∀ y∈xs, y<cap) ∧ x^6%p+(xs.map (fun y => y^6%p)).sum=i := by
    change (extend p (powers p cap t) ((List.range cap).drop 1)).testBit i ↔ _
    rw [extend_spec]
    have range (x : ℕ) : x∈(List.range cap).drop 1 ↔ 0<x ∧ x<cap := by
      rw [List.range_eq_range',List.drop_range',List.mem_range'_1]; omega
    constructor
    · rintro ⟨x,hx,le,rest⟩
      obtain ⟨xs,len,bd,sm⟩ := powers_spec.mp rest
      exact ⟨x,(range x).mp hx |>.1,(range x).mp hx |>.2,xs,len,bd,by omega⟩
    · rintro ⟨x,pos,lt,xs,len,bd,sm⟩
      refine ⟨x,(range x).mpr ⟨pos,lt⟩,by omega,powers_spec.mpr ⟨xs,len,bd,by omega⟩⟩

  let attainable (p t bits u : ℕ) : Bool :=
    (List.range (t+1)).any fun k => bits.testBit (u+k*p)

  have reduced_sum {p : ℕ} (xs : List ℕ) :
      (xs.map (fun x => x^6%p)).sum ≡ (xs.map (·^6)).sum [MOD p] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact (Nat.mod_modEq _ _).add ih

  have reduced_bound {p : ℕ} (hp : 0 < p) (xs : List ℕ) :
      (xs.map (fun x => x^6%p)).sum ≤ xs.length*p := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := Nat.mod_lt (x^6) hp
      omega

  have attainable_spec {p cap t u : ℕ} (hp : 0 < p) (hu : u<p) :
      attainable p t (primitive p cap t) u ↔ ∃ x : ℕ, 0<x ∧ x<cap ∧ ∃ xs : List ℕ,
        xs.length=t ∧ (∀ y∈xs, y<cap) ∧ x^6+(xs.map (·^6)).sum ≡ u [MOD p] := by
    change (List.range (t+1)).any (fun k => (primitive p cap t).testBit (u+k*p)) ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k,_,hit⟩
      obtain ⟨x,pos,lt,xs,len,bd,sm⟩ := primitive_spec.mp hit
      refine ⟨x,pos,lt,xs,len,bd,?_⟩
      have eq := (Nat.mod_modEq (x^6) p).add (reduced_sum (p:=p) xs)
      apply eq.symm.trans
      rw [sm]; simp [Nat.ModEq]
    · rintro ⟨x,pos,lt,xs,len,bd,eq⟩
      let s := x^6%p+(xs.map (fun y => y^6%p)).sum
      have congr : s%p=u :=
        Eq.trans (((Nat.mod_modEq (x^6) p).add (reduced_sum xs)).trans eq) (Nat.mod_eq_of_lt hu)
      have smaller : s<(t+1)*p := by
        have h := reduced_bound hp xs
        rw [len] at h
        dsimp [s]; rw [Nat.add_mul,Nat.one_mul]
        have := Nat.mod_lt (x^6) hp
        omega
      refine ⟨s/p,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr smaller),primitive_spec.mpr ?_⟩
      refine ⟨x,pos,lt,xs,len,bd,?_⟩
      change s = u + s / p * p
      rw [←congr,Nat.mod_add_div']

  let misses (p t : ℕ) : List ℕ :=
    let bits := primitive p p t
    (List.range p).filter fun u => !attainable p t bits u




  let unusual : List ℕ := [13,19,31,67,79,139,223]

  have special : unusual.all fun q =>
      (List.range 4).all (fun t => misses q (t+2) == exceptions (t+3) q) := sixth_special_catalog
  by_cases unusualP : p∈unusual
  · rw [←attainable_spec hp.pos hu]
    have tab := List.all_eq_true.mp special p unusualP
    have hit := List.all_eq_true.mp tab (r-3) (List.mem_range.mpr (by omega))
    have list : misses p (r-1)=exceptions r p := by
      have e := beq_iff_eq.mp hit
      simpa only [show r-3+2=r-1 by omega,show r-3+3=r by omega] using e
    rw [←list]; simp [misses,hu]
  · have empty : exceptions r p=[] := by
      unfold unusual at unusualP
      interval_cases r <;> unfold exceptions <;> split <;> simp_all
    simp only [empty,List.not_mem_nil,not_false_eq_true,iff_true]
    obtain ⟨x,pos,lt,xs,len,bd,mod⟩ := ordinary_three (u:=u) hp lo hi h7 unusualP
    let ys := xs++List.replicate (r-3) 0
    refine ⟨x,pos,lt,ys,?_,?_,?_⟩
    · dsimp [ys]; simp [len]; omega
    · intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact bd y h
      · have := List.eq_of_mem_replicate h
        omega
    · simpa [ys,List.map_replicate] using mod

/-- For every positive modulus the witnesses may be chosen distinct and positive.
Solubility over every prime-power modulus is sufficient. -/
theorem all_moduli_iff_prime_powers {r n : ℕ} :
    (∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
        (∀ x∈xs, 0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ xs : List ℕ, xs.length=r ∧
        (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  constructor
  · intro all p hp k
    obtain ⟨xs,len,_,_,eq⟩ := all (p^k) (pow_pos hp.pos _)
    exact ⟨xs,len,eq⟩
  · intro every M positive
    let W (m : ℕ) : Prop := ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD m]
    have all (m : ℕ) : 0 < m → W m := by
      induction m using Nat.recOnPrimePow with
      | zero => omega
      | one =>
        intro _
        exact ⟨List.replicate r 0,by simp,show _ % 1 = n % 1 by simp only [Nat.mod_one]⟩
      | prime_pow_mul a p k hp hpa _ ih =>
        intro positive
        have cop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
        have hs := (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_mul (r:=r) (k:=1) (n:=n) cop)
        simp only [pow_one] at hs
        exact hs.mpr ⟨every p hp k,ih (Nat.pos_of_mul_pos_left positive)⟩
    have lift := (OMA.R_oeis_a350430_R1_H2_R1.Local.distinct_positive_iff (r:=r) (k:=1) (n:=n) positive)
    simp only [pow_one] at lift
    exact lift.mp (all M positive)

private theorem large_primitive {p r n : ℕ} (hp : p.Prime) (large : 1297 < p) (lo : 3 ≤ r) :
    ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧ x^6+(xs.map (·^6)).sum ≡ n [MOD p] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x,y,z,hx,_,_,eq⟩ := SixthGoodPrimes.three_unit_sixths_of_large hp large (n : ZMod p)
  have unit : ¬p∣x.val := fun dv => hx (by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr dv)
  refine ⟨x.val,unit,y.val::z.val::List.replicate (r-3) 0,by simp; omega,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [List.map_replicate,add_assoc] using eq

/-- All local congruence obstructions for three, four, five or six sixth powers.
Only the three small-prime tests and the seven primes in the table need to be examined. -/
theorem all_moduli_finite_test {r n : ℕ} (lo : 3≤r) (hi : r≤6) :
    let exceptions (r p : ℕ) : List ℕ :=
      match r,p with
      | 3,13 => [4,5,6,7,8,9]
      | 3,19 => [5,16,17]
      | 3,31 => [0,15,23,27,29,30]
      | 3,67 | 3,79 | 3,139 | 3,223 => [0]
      | 4,13 => [5,6,7,8]
      | 4,31 => [0]
      | 5,13 => [6,7]
      | _,_ => []
    (∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
        (∀ x∈xs, 0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔
      n=0 ∨ ((∀ p m : ℕ, (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7) →
        ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r) ∧
      ∀ p ∈ ([13,19,31,67,79,139,223] : List ℕ),
        ∃ j v : ℕ, n=p^(6*j)*v ∧ v%p∉exceptions r p) := by
  intro exceptions
  rw [all_moduli_iff_prime_powers]
  let P (p u : ℕ) : Prop := ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧
    x^6+(xs.map (·^6)).sum ≡ u [MOD p]
  have finiteTest (p : ℕ) (hp : p.Prime) (low : 5≤p) (top : p≤1297) (h7 : p≠7) (u : ℕ) :
      P p u ↔ u%p∉exceptions r p := by
    exact (primitive_residues_iff hp.pos (by omega : 0<r)).trans
      (finite_exception_table hp low top h7 lo hi (Nat.mod_lt u hp.pos))
  have coprime (p : ℕ) (hp : p.Prime) (low : 5 ≤ p) : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2*3 from dv)
    rcases this with dv|dv
    · have := Nat.le_of_dvd (by decide : 0<2) dv; omega
    · have := Nat.le_of_dvd (by decide : 0<3) dv; omega
  constructor
  · intro all
    by_cases z : n=0
    · exact Or.inl z
    right
    constructor
    · intro p m rule
      have hp : p.Prime := by rcases rule with eq|eq|eq <;> cases eq <;> decide
      exact ((OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff rule hi).mp (all p hp)).resolve_left z
    · intro p inside
      have facts : p.Prime ∧ 5≤p ∧ p≤1297 ∧ p≠7 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
        rcases inside with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
      obtain ⟨hp,low,top,h7⟩ := facts
      obtain ⟨j,v,eq,prim⟩ := ((all_powers_iff_primitive hp (coprime p hp low)).mp (all p hp)).resolve_left z
      exact ⟨j,v,eq,(finiteTest p hp low top h7 v).mp prim⟩
  · rintro (rfl|⟨small,special⟩) p hp
    · intro k
      exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq]⟩
    by_cases sm : p=2 ∨ p=3 ∨ p=7
    · rcases sm with rfl|rfl|rfl
      · have h : ((2,8):ℕ×ℕ)=(2,8) ∨ (2,8)=(3,9) ∨ (2,8)=(7,7) := Or.inl rfl
        exact (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff h hi).mpr (Or.inr (small 2 8 h))
      · have h : ((3,9):ℕ×ℕ)=(2,8) ∨ (3,9)=(3,9) ∨ (3,9)=(7,7) := Or.inr (Or.inl rfl)
        exact (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff h hi).mpr (Or.inr (small 3 9 h))
      · have h : ((7,7):ℕ×ℕ)=(2,8) ∨ (7,7)=(3,9) ∨ (7,7)=(7,7) := Or.inr (Or.inr rfl)
        exact (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff h hi).mpr (Or.inr (small 7 7 h))
    have low : 5≤p := by
      have hl := hp.two_le
      have h4 : p≠4 := by rintro rfl; norm_num at hp
      omega
    have h7 : p≠7 := fun eq => sm (Or.inr (Or.inr eq))
    apply (all_powers_iff_primitive hp (coprime p hp low)).mpr
    right
    by_cases top : p≤1297
    · by_cases inside : p∈([13,19,31,67,79,139,223] : List ℕ)
      · obtain ⟨j,v,eq,hit⟩ := special p inside
        exact ⟨j,v,eq,(finiteTest p hp low top h7 v).mpr hit⟩
      · refine ⟨0,n,by simp,(finiteTest p hp low top h7 n).mpr ?_⟩
        have empty : exceptions r p=[] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
          dsimp only [exceptions]
          split <;> first | rfl | omega
        simp [empty]
    · exact ⟨0,n,by simp,large_primitive hp (by omega) lo⟩

private theorem enough_at_small {p m r n : ℕ}
    (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) (hr : 9≤r) (k : ℕ) :
    ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  have hpp : 0<p := by rcases rule with eq|eq|eq <;> cases eq <;> decide
  have hm : 1 < m ∧ m≤9 := by rcases rule with eq|eq|eq <;> cases eq <;> decide
  let W := n+m*p^k
  let t := (W-1)%m
  have hmpos : 0 < m := by omega
  have big : 0<W := Nat.add_pos_right _ (Nat.mul_pos hmpos (pow_pos hpp k))
  have ht : t < m := Nat.mod_lt _ (by omega)
  have ar := Nat.mod_add_div (W-1) m
  have eq : W-t = 1+m*((W-1)/m) := by dsimp only [t]; omega
  have unit : (W-t)%m=1 := by rw [eq]; simp [Nat.mod_eq_of_lt hm.1]
  obtain ⟨x,hx⟩ := OMA.R_oeis_a350430_R1_H2_R1.Local.local_unit_root p m
    rule unit k
  refine ⟨x :: (List.replicate t 1 ++ List.replicate (r-t-1) 0),by simp; omega,?_⟩
  simp only [List.map_cons,List.map_append,List.map_replicate,List.sum_cons,List.sum_append,
    one_pow,zero_pow (by decide : 6≠0),List.sum_replicate,smul_zero,add_zero,nsmul_eq_mul,mul_one]
  apply (hx.add_right t).trans
  have htW : t≤W := (Nat.mod_le ..).trans (Nat.sub_le ..)
  rw [Nat.sub_add_cancel htW]
  simp [W,Nat.ModEq]

/-- At every positive modulus nine or more summands suffice for every target.
Each representative may be chosen positive and distinct from the others. -/
theorem all_targets_of_nine_le {r : ℕ} (hr : 9≤r) (n : ℕ) :
    ∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M] := by
  apply all_moduli_iff_prime_powers.mpr
  intro p hp k
  by_cases sm : p=2 ∨ p=3 ∨ p=7
  · rcases sm with rfl|rfl|rfl
    · exact enough_at_small (m:=8) (Or.inl rfl) hr k
    · exact enough_at_small (m:=9) (Or.inr (Or.inl rfl)) hr k
    · exact enough_at_small (m:=7) (Or.inr (Or.inr rfl)) hr k
  have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun dv => by
    rcases hp.dvd_mul.mp (show p∣2*3 from dv) with d|d
    · exact sm (Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one))
    · exact sm (Or.inr (Or.inl ((Nat.prime_three.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one))))
  have low : 5≤p := by
    have hl := hp.two_le
    have h4 : p≠4 := by rintro rfl; norm_num at hp
    omega
  have prim : ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=6 ∧
      x^6+(xs.map (·^6)).sum ≡ n [MOD p] := by
    by_cases top : p≤1297
    · apply (primitive_residues_iff hp.pos (by decide : 0<6)).mpr
      apply (finite_exception_table hp low top (by omega) (by decide : 3≤6) (by decide)
        (Nat.mod_lt n hp.pos)).mpr
      simp
    · exact large_primitive hp (by omega) (by decide : 3≤6)
  obtain ⟨xs,len,eq⟩ := primitive_lifts hp cop prim k
  exact ⟨xs++List.replicate (r-6) 0,by simp [len]; omega,by simpa [List.map_replicate] using eq⟩

/-- The residue 9 modulo 27 cannot be represented by fewer than nine sixth powers. -/
theorem nine_mod_twenty_seven {xs : List ℕ} (eq : (xs.map (·^6)).sum ≡ 9 [MOD 27]) :
    9≤xs.length := by
  let C (ys : List ℕ) := (ys.filter (fun t => !(3∣t))).length
  have count (ys : List ℕ) : (ys.map (·^6)).sum ≡ C ys [MOD 9] := by
    induction ys with
    | nil => rfl
    | cons t ts ih =>
      have residue : t^6%9 = if 3∣t then 0 else 1 := by
        have h : ∀ i : Fin 9, i.val^6%9=if 3∣i.val then 0 else 1 := by decide
        have d : 3∣t%9 ↔ 3∣t := by omega
        simpa [Nat.pow_mod,d] using h ⟨t%9,Nat.mod_lt _ (by decide)⟩
      by_cases d : 3∣t
      · have e : t^6 ≡ 0 [MOD 9] := by simpa [Nat.ModEq,d] using residue
        simpa [C,d] using e.add ih
      · have e : t^6 ≡ 1 [MOD 9] := by simpa [Nat.ModEq,d] using residue
        simpa [C,d,Nat.add_comm] using e.add ih
  by_contra! low
  have le : C xs ≤ xs.length := List.length_filter_le _ _
  have zero : C xs=0 := by
    have e := (count xs).symm.trans (eq.of_dvd (by decide : 9∣27))
    change C xs%9=0 at e
    omega
  have all : ∀ t∈xs,3∣t := by
    intro t ht
    by_contra notdiv
    have mem : t∈xs.filter (fun k => !(3∣k)) := by simp [ht,notdiv]
    have nil := List.length_eq_zero_iff.mp (show (xs.filter (fun k => !(3∣k))).length=0 from zero)
    simp [nil] at mem
  have every (ys : List ℕ) (h : ∀t∈ys,3∣t) : 27∣(ys.map (·^6)).sum := by
    induction ys with
    | nil => simp
    | cons t ts ih =>
      have d := h t (by simp)
      have dv : 27∣t^6 := (show 27∣3^6 by decide).trans (pow_dvd_pow_of_dvd d 6)
      exact dvd_add dv (ih (fun t ht => h t (by simp [ht])))
  exact (by decide : ¬27∣9) ((eq.dvd_iff (dvd_refl _)).mp (every _ all))

/-- Nine is the exact least number of distinct positive sixth powers sufficient
for every residue at every positive modulus. -/
theorem universal_sixth_power_count_iff (r : ℕ) :
    (∀ z : ℤ, ∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (((xs.map (fun x : ℕ => x^6)).sum : ℕ) : ℤ) ≡ z [ZMOD (M : ℤ)]) ↔ 9≤r := by
  constructor
  · intro all
    obtain ⟨xs,len,_,_,eq⟩ := all 9 27 (by decide)
    exact len ▸ nine_mod_twenty_seven (Int.natCast_modEq_iff.mp eq)
  · intro hr z M hM
    have : NeZero M := ⟨hM.ne'⟩
    obtain ⟨xs,len,uniq,pos,eq⟩ := all_targets_of_nine_le hr (z : ZMod M).val M hM
    refine ⟨xs,len,uniq,pos,(ZMod.intCast_eq_intCast_iff ..).mp ?_⟩
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff ..).mpr eq

end SixthResidues

private lemma local_residue (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    ∃ m : ℕ, 6 < m ∧ ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m] := by
  have get (m : ℕ) (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) :
      6 < m ∧ ∀ x : ℕ, x^6 ≡ (if p ∣ x then 0 else 1) [MOD m] := by
    obtain ⟨_, size, _, law⟩ := Local.parameters rule
    refine ⟨size, fun x => ?_⟩
    by_cases d : p ∣ x <;> simpa [Nat.ModEq, d, Nat.mod_eq_of_lt (by omega : 1 < m)] using law x
  rcases hp with rfl | rfl | rfl
  · exact ⟨8, get 8 (Or.inl rfl)⟩
  · exact ⟨9, get 9 (Or.inr (Or.inl rfl))⟩
  · exact ⟨7, get 7 (Or.inr (Or.inr rfl))⟩

theorem sixth_unit_count {s : Finset ℕ} {N p : ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    (s.filter fun x => ¬p ∣ x).card = if p ∣ N then 0 else 1 := by
  obtain ⟨m, hm, hr⟩ := local_residue p hp
  have h := count_mod hr s
  rw [he] at h
  have b := Finset.card_filter_le s (fun x => ¬ p ∣ x)
  exact (h.symm.trans (hr N)).eq_of_lt_of_lt (by omega) (by split <;> omega)

private lemma dilation (p : ℕ) (hp : 0 < p) : Function.Injective (fun x : ℕ => p*x) := by
  intro a b h; exact Nat.eq_of_mul_eq_mul_left hp h

private lemma scale_ways {p N : ℕ} (hp : 0 < p) (s : Finset ℕ) :
    s.image (fun x => p*x) ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = (p*N) ^ 6)
      ↔ s ∈ ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6) := by
  rw [mem_ways, mem_ways, Finset.card_image_of_injective _ (dilation p hp),
    Finset.sum_image (fun i _ j _ h => dilation p hp h)]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  have hs : s.image (fun x => p*x) ⊆ Finset.Icc 1 (p*N) ↔ s ⊆ Finset.Icc 1 N := by
    rw [Finset.image_subset_iff]
    change (∀ x ∈ s, p*x ∈ Finset.Icc 1 (p*N)) ↔ (∀ x ∈ s, x ∈ Finset.Icc 1 N)
    simp [Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.mul_le_mul_left_iff hp, hp.ne']
  simp [hs, hp.ne']

/-- If each representation has all its bases divisible by p, division by p is onto. -/
private theorem reps_scale_of_common {p N : ℕ} (hpos : 0 < p)
    (all : ∀ s ∈ ((Finset.Icc 1 (p*N)).powersetCard 6).filter
      (fun a => ∑ x ∈ a, x^6 = (p*N)^6), ∀ x ∈ s, p ∣ x) :
    reps (p*N) = reps N := by
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways (p*N)).card = (ways N).card
  have hw : ways (p*N) = (ways N).image (fun s => s.image (fun x => p*x)) := by
    ext s
    constructor
    · intro hs
      have h {x : ℕ} (hx : x ∈ s) := all s hs x hx
      let u := s.image (fun x => x/p)
      have hinv : u.image (fun x => p*x) = s := by
        ext x
        simp only [u, Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (h hz)]
        · intro hx
          exact ⟨x/p, ⟨x, hx, rfl⟩, Nat.mul_div_cancel' (h hx)⟩
      exact Finset.mem_image.mpr ⟨u, (scale_ways hpos u).mp (hinv ▸ hs), hinv⟩
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact (scale_ways hpos u).mpr hu
  rw [hw, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hpos))]

/-- Removing a factor 2, 3, or 7 preserves the exact count. -/
theorem reps_scale (p N : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) :
    reps (p*N) = reps N := by
  apply reps_scale_of_common (by omega)
  intro s hs x hx
  obtain ⟨_, hc, he⟩ := mem_ways.mp hs
  have h := sixth_unit_count hc he hp
  simp only [dvd_mul_right, if_true, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, not_not] at h
  exact h hx

/-- Scaling the six summands always gives distinct representations of the larger base. -/
theorem reps_dvd_le {d N : ℕ} (hN : 0 < N) (hd : d ∣ N) : reps d ≤ reps N := by
  obtain ⟨p, rfl⟩ := hd
  have hp : 0 < p := Nat.pos_of_mul_pos_left hN
  rw [Nat.mul_comm d p]
  let ways (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
    (fun a => ∑ x ∈ a, x ^ 6 = N ^ 6)
  change (ways d).card ≤ (ways (p*d)).card
  have inj := Finset.image_injective (dilation p hp)
  rw [← Finset.card_image_of_injective (ways d) inj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  exact (scale_ways hp u).mpr hu

/-- Every positive base has the same representation count as its factor coprime to 42. -/
theorem reps_core (N : ℕ) (hn : 0 < N) :
    ∃ a b c u : ℕ, N = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps N = reps u := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    have divide (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) (hd : p ∣ n) :
        ∃ a b c u : ℕ, n = 2^a*3^b*7^c*u ∧ u.Coprime 42 ∧ reps n = reps u := by
      obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p*m := by
        calc m = 1*m := by simp
             _ < p*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
      obtain ⟨a,b,c,u,e,hu,hr⟩ := ih m hlt hm
      have eq := (reps_scale p m hp).trans hr
      rcases hp with rfl | rfl | rfl
      · exact ⟨a+1,b,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b+1,c,u, by rw [e, pow_succ]; ring, hu, eq⟩
      · exact ⟨a,b,c+1,u, by rw [e, pow_succ]; ring, hu, eq⟩
    by_cases h2 : 2 ∣ n
    · exact divide 2 (Or.inl rfl) h2
    by_cases h3 : 3 ∣ n
    · exact divide 3 (Or.inr (Or.inl rfl)) h3
    by_cases h7 : 7 ∣ n
    · exact divide 7 (Or.inr (Or.inr rfl)) h7
    refine ⟨0,0,0,n,by simp, ?_,rfl⟩
    rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm⟩,
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm⟩

private theorem residue13 (x : ℕ) :
    x^6 % 13 = 0 ∧ 13 ∣ x ∨ x^6 % 13 = 1 ∧ ¬13 ∣ x ∨ x^6 % 13 = 12 ∧ ¬13 ∣ x := by
  have small : ∀ a : Fin 13, a.val^6 % 13 = 0 ∧ a.val = 0 ∨
      a.val^6 % 13 = 1 ∧ a.val ≠ 0 ∨ a.val^6 % 13 = 12 ∧ a.val ≠ 0 := by decide
  simpa only [Nat.pow_mod, Nat.mod_mod, Nat.dvd_iff_mod_eq_zero] using small ⟨x%13, by omega⟩

/-- The number of bases divisible by 13 is odd exactly when N is a unit modulo 13. -/
theorem thirteen_parity {N : ℕ} {s : Finset ℕ} (hs : s.card = 6)
    (he : ∑ x ∈ s, x^6 = N^6) :
    (s.filter fun x => 13 ∣ x).card % 2 = if 13 ∣ N then 0 else 1 := by
  let f (x : ℕ) := if 13 ∣ x then 1 else if x^6 % 13 = 1 then 2 else 0
  have step (x : ℕ) : x^6+1 ≡ f x [MOD 13] := by
    rcases residue13 x with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
      simp [Nat.ModEq, f, hd, Nat.add_mod, hr]
  have evenStep (x : ℕ) : f x ≡ (if 13 ∣ x then 1 else 0) [MOD 2] := by
    by_cases hd : 13 ∣ x <;> by_cases hu : x^6 % 13 = 1 <;> simp [Nat.ModEq,f,hd,hu]
  have sum_mod (t : Finset ℕ) : (∑ x ∈ t, (x^6+1)) ≡ (∑ x ∈ t, f x) [MOD 13] ∧
      (∑ x ∈ t, f x) ≡ (t.filter fun x => 13 ∣ x).card [MOD 2] := by
    induction t using Finset.induction_on with
    | empty => exact ⟨rfl,rfl⟩
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, Finset.filter_insert]
      refine ⟨(step a).add ih.1, ?_⟩
      by_cases hd : 13 ∣ a <;> simpa [hd, ha, Finset.mem_filter, add_comm] using (evenStep a).add ih.2
  have e := (sum_mod s).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, he, hs] at e
  have cap : ∑ x ∈ s, f x ≤ 12 := by
    calc
      _ ≤ ∑ _x ∈ s, 2 := Finset.sum_le_sum fun x _ => by
        dsimp [f]; split <;> (try split) <;> omega
      _ = 12 := by simp [hs]
  have even := (sum_mod s).2
  change _ % 13 = _ % 13 at e
  change _ % 2 = _ % 2 at even
  rcases residue13 N with ⟨hr,hd⟩|⟨hr,hd⟩|⟨hr,hd⟩ <;>
    rw [Nat.add_mod, hr] at e <;> simp [hd] <;> omega

/-- Pearson's six distinct summands give at least one representation.
Source: John Pearson, Zenodo record 24809896 (December 2026). -/
theorem pearson_representation : 0 < reps 32673727 := by
  apply Finset.card_pos.mpr
  let s : Finset ℕ := {10874440,14329791,16860816,17333484,21743400,31884216}
  refine ⟨s, mem_ways.mpr ⟨?_, ?_, ?_⟩⟩
  · dsimp only [s]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]
    decide
  · decide
  · decide

/-- The least common denominator of the normalized summands of all representations
divides N and preserves the exact number of representations. -/
theorem denominator_lcm (N : ℕ) (hN : 0 < N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
    L ∣ N ∧ reps L = reps N := by
  dsimp only
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  let L := W.lcm (fun s => s.lcm (fun x => N / N.gcd x))
  have hL : L ∣ N := Finset.lcm_dvd (fun s _ => Finset.lcm_dvd fun x _ =>
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N x))
  have hpL : 0 < L := Nat.pos_of_dvd_of_pos hL hN
  let p := N / L
  have eq : p*L = N := Nat.div_mul_cancel hL
  have hp : 0 < p := by
    apply Nat.pos_of_mul_pos_right (eq ▸ hN)
  refine ⟨hL, ?_⟩
  change reps L = reps N
  rw [←eq]
  apply (reps_scale_of_common hp ?_).symm
  intro s hs x hx
  rw [eq] at hs
  have dsum : N / N.gcd x ∣ s.lcm (fun y => N / N.gcd y) :=
    Finset.dvd_lcm (f := fun y => N / N.gcd y) hx
  have drep : s.lcm (fun y => N / N.gcd y) ∣ L :=
    Finset.dvd_lcm (f := fun t : Finset ℕ => t.lcm (fun y => N / N.gcd y)) (show s ∈ W from hs)
  have dx := dsum.trans drep
  have gn := Nat.gcd_dvd_left N x
  have gp := Nat.pos_of_dvd_of_pos gn hN
  have d1 := (Nat.div_dvd_iff_dvd_mul gn gp).mp dx
  have d2 : p ∣ N.gcd x := by
    apply (Nat.div_dvd_iff_dvd_mul hL hpL).mpr
    simpa [Nat.mul_comm] using d1
  exact d2.trans (Nat.gcd_dvd_right N x)

/-- In particular, any minimum for a prescribed representation count is the LCM of
the denominators of its representations, each already in lowest terms. -/
theorem lcm_of_least {c N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = c} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.lcm (fun s => s.lcm (fun x => N / N.gcd x)) = N := by
  dsimp only
  obtain ⟨hd, he⟩ := denominator_lcm N hN
  exact Nat.le_antisymm (Nat.le_of_dvd hN hd) (least.2 (he.trans least.1))

/-- The LCM attached to one representation is its base after dividing by the
common factor of the base and its summands. -/
theorem primitive_base (N : ℕ) (hN : 0 < N) (s : Finset ℕ) :
    s.lcm (fun x => N / N.gcd x) = N / N.gcd (s.gcd id) := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.div_self hN]
  | @insert x s hx ih =>
    rw [Finset.lcm_insert, Finset.gcd_insert, ih]
    change (N / N.gcd x).lcm (N / N.gcd (s.gcd id)) = N / N.gcd (x.gcd (s.gcd id))
    rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left N x) (Nat.gcd_dvd_left N _)]
    simp [Nat.gcd_left_comm, Nat.gcd_comm]

/-- The least base with exactly six representations is the LCM of their six
primitive bases. -/
theorem six_primitive_bases {N : ℕ} (hN : 0 < N) (least : IsLeast {m : ℕ | reps m = 6} N) :
    let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
    W.card = 6 ∧ W.lcm (fun s => N / N.gcd (s.gcd id)) = N := by
  dsimp only
  refine ⟨least.1, ?_⟩
  simpa only [primitive_base N hN] using lcm_of_least hN least

private theorem gcd_scale (p : ℕ) (s : Finset ℕ) :
    (s.image (fun x => p*x)).gcd id = p * s.gcd id := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.image_insert, Finset.gcd_insert, ih, Finset.gcd_insert]
    exact Nat.gcd_mul_left p x (s.gcd id)

private theorem primitive_fiber (p n : ℕ) (hp : 0 < p) :
    let W (N : ℕ) := ((Finset.Icc 1 N).powersetCard 6).filter
      (fun u => ∑ x ∈ u, x ^ 6 = N ^ 6)
    ((W (p*n)).filter (fun s => (p*n).gcd (s.gcd id) = p)) =
      ((W n).filter (fun s => n.gcd (s.gcd id) = 1)).image
        (fun s => s.image (fun x => p*x)) := by
  dsimp only
  ext s
  constructor
  · intro hs
    obtain ⟨hrep, hcommon⟩ := Finset.mem_filter.mp hs
    have all {x : ℕ} (hx : x ∈ s) : p ∣ x := by
      have h := Nat.gcd_dvd_right (p*n) (s.gcd id)
      rw [hcommon] at h
      exact h.trans (Finset.gcd_dvd (f := id) hx)
    let u := s.image (fun x => x/p)
    have hinv : u.image (fun x => p*x) = s := by
      ext x
      simp only [u, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rwa [Nat.mul_div_cancel' (all hz)]
      · intro hx
        exact ⟨x/p, ⟨x,hx,rfl⟩, Nat.mul_div_cancel' (all hx)⟩
    have h := gcd_scale p u
    rw [hinv] at h
    rw [h, Nat.gcd_mul_left] at hcommon
    have h1 : n.gcd (u.gcd id) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp (by simpa using hcommon)
    exact Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨(scale_ways hp u).mp (hinv ▸ hrep), h1⟩, hinv⟩
  · intro hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hrep, hgcd⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(scale_ways hp u).mpr hrep, ?_⟩
    rw [gcd_scale, Nat.gcd_mul_left, hgcd, mul_one]

/-- Each representation has a unique primitive representation at a divisor of N. -/
theorem reps_primitive_divisor_sum (N : ℕ) (hN : 0 < N) :
    let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
      (fun s => ∑ x ∈ s, x^6 = n^6)
    reps N = ∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card := by
  let W (n : ℕ) := ((Finset.Icc 1 n).powersetCard 6).filter
    (fun s => ∑ x ∈ s, x^6 = n^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  change (W N).card = ∑ d ∈ N.divisors, prim d
  have maps : (W N : Set (Finset ℕ)).MapsTo (fun s => N.gcd (s.gcd id)) (↑N.divisors) :=
    fun s _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hN.ne'⟩
  rw [Finset.card_eq_sum_card_fiberwise maps, ← Nat.sum_div_divisors N prim]
  apply Finset.sum_congr rfl
  intro p hpd
  obtain ⟨hpN,_⟩ := Nat.mem_divisors.mp hpd
  have hp := Nat.pos_of_dvd_of_pos hpN hN
  have e : p*(N/p) = N := Nat.mul_div_cancel' hpN
  have hf := primitive_fiber p (N/p) hp
  dsimp only at hf
  rw [e] at hf
  change ((W N).filter (fun s => N.gcd (s.gcd id) = p)) =
    (((W (N/p)).filter (fun s => (N/p).gcd (s.gcd id) = 1)).image
      (fun s => s.image (fun x => p*x))) at hf
  rw [hf, Finset.card_image_of_injective _ (Finset.image_injective (dilation p hp))]

/-- The least base with exactly six representations has a coprime core equal to
itself. Every proper divisor has at most five representations. -/
theorem least_counterexample (h : ∃ N : ℕ, reps N = 6) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime 42 ∧ reps N = 6 ∧
      ∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5 := by
  classical
  let N := Nat.find h
  have he : reps N = 6 := Nat.find_spec h
  have hn : 0 < N := by
    by_contra! hN
    have hz := OMA.R_oeis_a350430_R1.reps_eq_zero_of_lt N (by omega)
    omega
  obtain ⟨a,b,c,u,e,hu,hr⟩ := reps_core N hn
  have hud : u ∣ N := ⟨2^a*3^b*7^c, by rw [e, Nat.mul_comm u]⟩
  have hle := Nat.le_of_dvd hn hud
  have hge : N ≤ u := Nat.find_min' h (hr.symm.trans he)
  have hnu := Nat.le_antisymm hge hle
  refine ⟨N, hn, hnu ▸ hu, he, ?_⟩
  intro d hd hlt
  have hbound := reps_dvd_le hn hd
  have hne : reps d ≠ 6 := Nat.find_min h hlt
  omega

private lemma strict_base {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Icc 1 N)
    (hc : s.card = 6) (he : ∑ t ∈ s, t^6 = N^6) (x : ℕ) (hx : x ∈ s) : x < N := by
  have hxn := (Finset.mem_Icc.mp (hs hx)).2
  obtain ⟨y, hy, hne⟩ := s.exists_mem_ne (by omega) x
  have hypos := (Finset.mem_Icc.mp (hs hy)).1
  have hy' := Finset.single_le_sum (f := fun t : ℕ => t^6) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hne,hy⟩)
  have hsum := Finset.sum_erase_add s (fun t : ℕ => t^6) hx
  have hy6 : 0 < y^6 := pow_pos hypos 6
  by_contra! h
  obtain rfl : x = N := by omega
  omega

/-- All other sixth powers contribute multiples of the full sixth power of p. -/
theorem unit_lift {n p x : ℕ} {s : Finset ℕ} (sum : ∑ t ∈ s, t^6 = n^6)
    (one : (s.filter fun t => ¬p∣t).card = 1) (mem : x ∈ s) (unit : ¬p∣x) :
    x^6 ≡ n^6 [MOD p^6] := by
  have hx : x ∈ s.filter (fun t => ¬p∣t) := Finset.mem_filter.mpr ⟨mem, unit⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp one
  have ex : x = v := Finset.mem_singleton.mp (hv ▸ hx)
  have div : p^6 ∣ ∑ t ∈ s.erase x, t^6 := by
    apply Finset.dvd_sum
    intro t ht
    apply pow_dvd_pow_of_dvd
    by_contra h
    have hit : t ∈ s.filter (fun a => ¬p∣a) := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ht).2, h⟩
    have et : t = v := Finset.mem_singleton.mp (hv ▸ hit)
    exact (Finset.mem_erase.mp ht).1 (et.trans ex.symm)
  have z := Nat.modEq_zero_iff_dvd.mpr div
  have h := (z.add_right (x ^ 6)).symm
  rwa [Nat.zero_add, Finset.sum_erase_add _ _ mem, sum] at h


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- No base coprime to 42 below 1837 can carry a six-term representation. -/
theorem finite_cutoff {s : Finset ℕ} {n : ℕ}
    (sum : ∑ t ∈ s, t^6 = n^6) (lt : ∀ t∈s, t<n)
    (hn2 : ¬2∣n) (hn3 : ¬3∣n) (hn7 : ¬7∣n)
    (units : ∀ p : ℕ, p=2 ∨ p=3 ∨ p=7 → (s.filter fun t => ¬p∣t).card=1) :
    1837 ≤ n := by
  let sixthKey (x : ℕ) := x^6 % 117649
  let buckets : Std.TreeMap ℕ (List ℕ) :=
    (List.range 1837).foldl (fun acc x => acc.insert (sixthKey x) (x :: acc.getD (sixthKey x) [])) {}


  let eligible (n x : ℕ) : Bool :=
    (x % 2 == 0 || x^6 % 64 == n^6 % 64) &&
    (x % 3 == 0 || x^6 % 729 == n^6 % 729) &&
    (x % 7 == 0 || x^6 % 117649 == n^6 % 117649)

  let hasUnit (n p : ℕ) (xs : List ℕ) : Bool :=
    xs.any fun x => x<n && x % p != 0 && eligible n x

  let blocked (n : ℕ) : Bool :=
    n % 2 == 0 || n % 3 == 0 || n % 7 == 0 ||
    !hasUnit n 7 (buckets.getD (sixthKey n) []) || !hasUnit n 3 (List.range n) || !hasUnit n 2 (List.range n)
  have valid_eligible {x : ℕ} (mem : x ∈ s) : eligible n x := by
    have lift (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
        x%p=0 ∨ x^6 % (p^6) = n^6 % (p^6) := by
      by_cases h : p ∣ x
      · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
      · exact Or.inr (unit_lift sum (units p hp) mem h)
    simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨lift 2 (by decide), lift 3 (by decide)⟩, lift 7 (by decide)⟩
  have indexed : (List.range 1837).all
      (fun x => (buckets.getD (sixthKey x) []).contains x) := by
    dsimp only [buckets, sixthKey]
    decide +kernel

  have table : (List.range 1837).all blocked := by
    dsimp only [blocked, hasUnit, eligible, buckets, sixthKey]
    decide +kernel
  by_contra! small
  have b := List.all_eq_true.mp table n (List.mem_range.mpr small)
  have witnesses (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
      hasUnit n p (if p=7 then buckets.getD (sixthKey n) [] else List.range n) := by
    have many := units p hp
    have pos : 0 < (s.filter fun t => ¬p∣t).card := by omega
    obtain ⟨t, inFilter⟩ := Finset.card_pos.mp pos
    obtain ⟨mem, nu⟩ := Finset.mem_filter.mp inFilter
    have tl := lt t mem
    apply List.any_eq_true.mpr
    refine ⟨t, ?_, ?_⟩
    · split
      next e =>
        subst p
        have div := unit_lift sum many mem nu
        have same : sixthKey t = sixthKey n := div
        rw [←same]
        exact List.contains_iff_mem.mp (List.all_eq_true.mp indexed t (List.mem_range.mpr (tl.trans small)))
      next => exact List.mem_range.mpr tl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨tl, fun e => nu (Nat.dvd_of_mod_eq_zero e)⟩, valid_eligible mem⟩
  have w2 := witnesses 2 (by decide)
  have w3 := witnesses 3 (by decide)
  have w7 := witnesses 7 (by decide)
  change hasUnit n 2 (List.range n) = true at w2
  change hasUnit n 3 (List.range n) = true at w3
  change hasUnit n 7 (buckets.getD (sixthKey n) []) = true at w7
  have h2 : n % 2 ≠ 0 := fun e => hn2 (Nat.dvd_of_mod_eq_zero e)
  have h3 : n % 3 ≠ 0 := fun e => hn3 (Nat.dvd_of_mod_eq_zero e)
  have h7 : n % 7 ≠ 0 := fun e => hn7 (Nat.dvd_of_mod_eq_zero e)
  simp [blocked, h2, h3, h7, w2, w3, w7] at b

open Std in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- The three exceptional terms may coincide. All remaining terms are multiples
of 42, and their rescaled sixth powers are checked by matching pair sums. -/
theorem joint_cutoff {s : Finset ℕ} {n : ℕ}
    (bounds : ∀ x∈s, 0 < x ∧ x < n) (hc : s.card=6)
    (sum : ∑ x ∈ s,x^6=n^6) (hn2 : ¬2∣n) (hn3 : ¬3∣n) (hn7 : ¬7∣n)
    (units : ∀ p : ℕ, p=2 ∨ p=3 ∨ p=7 → (s.filter fun x => ¬p∣x).card=1) :
    4097 ≤ n := by
  by_contra! small
  let roots (p k : ℕ) : List ℕ :=
    Nat.rec [0] (fun i prev => prev.flatMap fun r =>
      ((List.range p).map fun j => r + p^i*j).filter fun a => a^6%(p^(i+1)) == 1%(p^(i+1))) k

  let choicesRaw (n p : ℕ) : List ℕ :=
    let m := p^6
    (roots p 6).flatMap fun w =>
      (List.range (4096/m+1)).map fun j => n*w%m+m*j

  let eligible (n x : ℕ) : Bool :=
    (x%2 == 0 || x^6%64 == n^6%64) &&
    (x%3 == 0 || x^6%729 == n^6%729) &&
    (x%7 == 0 || x^6%117649 == n^6%117649)

  let choices (n p : ℕ) : List ℕ :=
    (choicesRaw n p).filter fun x => 0<x && x<n && x%p != 0 && eligible n x

  let pairSums : TreeSet ℕ := TreeSet.ofList
    ((List.range 98).flatMap fun a => (List.range 98).map fun b => a^6+b^6)

  let fits (k r : ℕ) : Bool :=
    match k with
    | 0 => r == 0
    | 1 => (List.range 98).any fun a => a^6 == r
    | t+2 => Nat.rec (fun x => pairSums.contains x) (fun _ prev x =>
        (List.range 98).any fun a => a^6≤x && prev (x-a^6)) t r

  let candidate (n a b c : ℕ) : Bool :=
    let e : Finset ℕ := {a,b,c}
    let k := 6-e.card
    let u := ∑ x ∈ e, x^6
    let r := (n^6-u)/42^6
    (e.filter (fun t => ¬2∣t)).card == 1 &&
      (e.filter (fun t => ¬3∣t)).card == 1 &&
      (e.filter (fun t => ¬7∣t)).card == 1 &&
      u ≤ n^6 && (n^6-u)%42^6 == 0 &&
      r%7 ≤ k && r%8 ≤ k && r%9 ≤ k &&
      fits k r

  let ruledOut (n : ℕ) : Bool :=
    n%2 == 0 || n%3 == 0 || n%7 == 0 ||
    !( (choices n 7).any fun a => (choices n 3).any fun b =>
      (choices n 2).any fun c => candidate n a b c )

  have roots_cover {p : ℕ} (hp : 0 < p) (k x : ℕ)
      (h : x^6 ≡ 1 [MOD p^k]) : x%(p^k) ∈ roots p k := by
    induction k with
    | zero => simp [roots,Nat.mod_one]
    | succ k ih =>
      let v := x%(p^(k+1))
      have vp : v < p^(k+1) := Nat.mod_lt _ (by positivity)
      have hd : p^k ∣ p^(k+1) := pow_dvd_pow _ (by omega)
      have u : v%(p^k) ∈ roots p k := by
        change x%(p^(k+1))%(p^k) ∈ _
        rw [Nat.mod_mod_of_dvd x hd]
        exact ih (h.of_dvd hd)
      have j : v/p^k < p := (Nat.div_lt_iff_lt_mul (pow_pos hp _)).mpr (by rwa [Nat.mul_comm,←pow_succ])
      change v ∈ List.flatMap _ (roots p k)
      apply List.mem_flatMap.mpr
      refine ⟨_,u,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr j,Nat.mod_add_div v _⟩,?_⟩⟩
      exact beq_iff_eq.mpr (((Nat.mod_modEq x _).pow 6).trans h)

  have raw_cover {n x p : ℕ} (px : x < 4097) (hp : p.Prime) (hn : ¬p∣n)
      (e : x^6 ≡ n^6 [MOD p^6]) : x ∈ choicesRaw n p := by
    let m := p^6
    have cp : n.Coprime m := ((hp.coprime_iff_not_dvd.mpr hn).symm).pow_right _
    have hm : 1 < m := one_lt_pow₀ hp.one_lt (by decide)
    obtain ⟨inv,_,hei⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hm
    have hi : n*inv ≡ 1 [MOD m] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using hei
    let w := (x*inv)%m
    have hroot : w^6 ≡ 1 [MOD m] := calc
      w^6 ≡ (x*inv)^6 [MOD m] := (Nat.mod_modEq _ _).pow 6
      _ = x^6*inv^6 := by ring
      _ ≡ n^6*inv^6 [MOD m] := e.mul_right _
      _ = (n*inv)^6 := by ring
      _ ≡ 1 [MOD m] := by simpa using hi.pow 6
    have wr : w∈roots p 6 := by
      have h := roots_cover hp.pos 6 w hroot
      have hw : w < p^6 := Nat.mod_lt _ (by omega)
      rwa [Nat.mod_eq_of_lt hw] at h
    have hx : n*w ≡ x [MOD m] := calc
      n*w ≡ n*(x*inv) [MOD m] := (Nat.mod_modEq _ _).mul_left _
      _ = x*(n*inv) := by ring
      _ ≡ x*1 [MOD m] := hi.mul_left _
      _ = x := by simp
    apply List.mem_flatMap.mpr
    refine ⟨w,wr,List.mem_map.mpr ⟨x/m,List.mem_range.mpr (by
      change x/m < 4096/m+1
      have : x / m ≤ 4096 / m := Nat.div_le_div_right (show x≤4096 by omega)
      omega),?_⟩⟩
    change n*w%m+m*(x/m)=x
    rw [show n*w%m=x%m from hx,Nat.mod_add_div]

  have fits_add {k a r : ℕ} (ha : a < 98) (ht : fits k r) :
      fits (k+1) (a^6+r) := by
    match k with
    | 0 =>
      have eq : r=0 := by simpa [fits] using ht
      subst r
      simp only [fits, Nat.add_zero, List.any_eq_true, beq_iff_eq]
      exact ⟨a,List.mem_range.mpr ha,rfl⟩
    | 1 =>
      have h : ∃ b ∈ List.range 98, b^6=r := by simpa [fits] using ht
      obtain ⟨b,hb,rfl⟩ := h
      simp only [fits,pairSums,TreeSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,
        List.mem_map]
      exact ⟨a,List.mem_range.mpr ha,b,hb,rfl⟩
    | k+2 =>
      apply List.any_eq_true.mpr
      refine ⟨a,List.mem_range.mpr ha,?_⟩
      simp
      exact ht

  have fits_sum (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x < 98) :
      fits s.card (∑ x ∈ s, (f x)^6) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx,Finset.sum_insert hx]
      exact fits_add (h x (Finset.mem_insert_self ..)) (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

  have sum_mod_small (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
      (h : ∀ v : Fin m, v.val^6 % m ≤ 1) : (∑ x ∈ s,(f x)^6) % m ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,Nat.add_mod]
      have v := h ⟨(f x)%m,Nat.mod_lt _ (by omega)⟩
      have e : ((f x)%m)^6 % m = (f x)^6 % m := (Nat.mod_modEq _ _).pow 6
      change ((f x)%m)^6 % m ≤ 1 at v
      rw [e] at v
      exact (Nat.mod_le _ _).trans (by omega)


  have numeric : (List.range 4097).all ruledOut := by
    dsimp only [ruledOut,choices,choicesRaw,roots,eligible,candidate,fits,pairSums]
    decide +kernel
  have ht := List.all_eq_true.mp numeric n (List.mem_range.mpr small)
  have isEligible {v : ℕ} (hv : v∈s) : eligible n v := by
    have l (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
        v%p=0 ∨ v^6%(p^6)=n^6%(p^6) := by
      by_cases h : p ∣ v
      · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
      · exact Or.inr (unit_lift sum (units p hp) hv h)
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    exact ⟨⟨l 2 (by decide),l 3 (by decide)⟩,l 7 (by decide)⟩
  have one (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=7) :
      ∃ x∈s, ¬p∣x ∧ x∈choices n p ∧ ∀ t∈s, ¬p∣t → t=x := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (units p hp)
    have hit : x∈s.filter (fun t => ¬p∣t) := hx ▸ Finset.mem_singleton_self x
    obtain ⟨mem,unit⟩ := Finset.mem_filter.mp hit
    obtain ⟨pos,lt⟩ := bounds x mem
    refine ⟨x,mem,unit,?_,fun t ht hu => Finset.mem_singleton.mp (hx ▸ Finset.mem_filter.mpr ⟨ht,hu⟩)⟩
    apply List.mem_filter.mpr
    have e : x^6%(p^6)=n^6%(p^6) := unit_lift sum (units p hp) mem unit
    have pp : p.Prime := by rcases hp with h|h|h <;> subst p <;> decide
    have pn : ¬p∣n := by rcases hp with h|h|h <;> subst p <;> assumption
    refine ⟨raw_cover (lt.trans small) pp pn e,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨pos,lt⟩,fun hz => unit (Nat.dvd_of_mod_eq_zero hz)⟩,isEligible mem⟩
  obtain ⟨a,ma,ua,ca,uniq7⟩ := one 7 (by decide)
  obtain ⟨b,mb,ub,cb,uniq3⟩ := one 3 (by decide)
  obtain ⟨c,mc,uc,cc,uniq2⟩ := one 2 (by decide)
  let e : Finset ℕ := {a,b,c}
  let rest := s \ e
  let r := ∑ x ∈ rest,(x/42)^6
  let u := ∑ x ∈ e,x^6
  have sub : e ⊆ s := by simp [e,Finset.insert_subset_iff,ma,mb,mc]
  have uniq {p w : ℕ} (hw : w∈e) (notdiv : ¬p∣w)
      (unique : ∀ t∈s, ¬p∣t → t=w) : (e.filter fun t => ¬p∣t).card=1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨w,Finset.ext (fun t => ?_)⟩
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨he,nu⟩ => unique t (sub he) nu,fun h => h ▸ ⟨hw,notdiv⟩⟩
  have u2 := uniq (w:=c) (by simp [e]) uc uniq2
  have u3 := uniq (w:=b) (by simp [e]) ub uniq3
  have u7 := uniq (w:=a) (by simp [e]) ua uniq7
  have allDiv (x) (hx : x∈rest) : 42∣x := by
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hx
    have ne : x≠a ∧ x≠b ∧ x≠c := by simpa [e] using he
    have d2 : 2∣x := by by_contra h; exact ne.2.2 (uniq2 x hs h)
    have d3 : 3∣x := by by_contra h; exact ne.2.1 (uniq3 x hs h)
    have d7 : 7∣x := by by_contra h; exact ne.1 (uniq7 x hs h)
    omega
  have scaled : 42^6*r = ∑ x ∈ rest,x^6 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Nat.mul_pow, Nat.mul_div_cancel' (allDiv x hx)]
  have total : 42^6*r+u = n^6 := by
    rw [scaled]
    exact (Finset.sum_sdiff sub).trans sum
  have number : rest.card = 6-e.card := by
    change (s \ e).card = _
    rw [Finset.card_sdiff_of_subset sub,hc]
  have diff : n^6-u = 42^6*r := by omega
  have mod0 : (n^6-u)%42^6=0 := by rw [diff]; simp
  have quo : (n^6-u)/42^6=r := by rw [diff]; exact Nat.mul_div_cancel_left _ (by decide)
  have guard (m : ℕ) (hm : 0 < m) (test : ∀ v : Fin m, v.val^6%m ≤ 1) :
      r % m ≤ 6 - e.card := number ▸ sum_mod_small rest (fun x => x/42) m hm test
  have test := fits_sum rest (fun x => x/42) (fun x hx => by
    have lt := (bounds x (Finset.mem_sdiff.mp hx).1).2
    omega)
  have accept : candidate n a b c := by
    change (((((((((e.filter _).card==1 && (e.filter _).card==1) && (e.filter _).card==1) &&
      decide (u≤n^6)) && ((n^6-u)%42^6==0)) && decide (((n^6-u)/42^6)%7≤6-e.card)) &&
      decide (((n^6-u)/42^6)%8≤6-e.card)) && decide (((n^6-u)/42^6)%9≤6-e.card)) &&
      fits (6-e.card) ((n^6-u)/42^6)) = true
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,quo]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨u2,u3⟩,u7⟩,by omega⟩,mod0⟩,guard 7 (by decide) (by decide)⟩,
      guard 8 (by decide) (by decide)⟩,guard 9 (by decide) (by decide)⟩,number ▸ test⟩
  have hit : ((choices n 7).any fun a => (choices n 3).any fun b =>
      (choices n 2).any fun c => candidate n a b c) :=
    List.any_eq_true.mpr ⟨a,ca,List.any_eq_true.mpr ⟨b,cb,List.any_eq_true.mpr ⟨c,cc,accept⟩⟩⟩
  have h2 : n%2 ≠ 0 := fun h => hn2 (Nat.dvd_of_mod_eq_zero h)
  have h3 : n%3 ≠ 0 := fun h => hn3 (Nat.dvd_of_mod_eq_zero h)
  have h7 : n%7 ≠ 0 := fun h => hn7 (Nat.dvd_of_mod_eq_zero h)
  simp [ruledOut,hit,h2,h3,h7] at ht

/-- A represented 42-coprime base must meet the simultaneous local tests. -/
theorem lower_bound_of_rep {N : ℕ} (hcop : N.Coprime 42) (h : 0 < reps N) :
    4097 ≤ N := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h
  obtain ⟨hsub, hc, he⟩ := mem_ways.mp hs
  have c := hcop
  rw [show 42 = 2*3*7 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at c
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp c.1.1.symm
  have h3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp c.1.2.symm
  have h7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp c.2.symm
  apply joint_cutoff (fun t ht => ⟨(Finset.mem_Icc.mp (hsub ht)).1, strict_base hsub hc he t ht⟩) hc he h2 h3 h7
  intro p hp
  have hnd : ¬ p ∣ N := by rcases hp with rfl|rfl|rfl <;> assumption
  simpa [hnd] using sixth_unit_count hc he hp

/-- All powers of 2, 3 and 7 times a positive coprime core below the cutoff
have zero representations. -/
theorem small_core_zero (a b c u : ℕ) (hcop : u.Coprime 42) (hu : u < 4097) :
    reps (2^a*3^b*7^c*u) = 0 := by
  have H (p k m : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 7) : reps (p^k*m) = reps m := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Nat.mul_assoc, reps_scale p _ hp, ih]
  rw [Nat.mul_assoc, Nat.mul_assoc, H 2 _ _ (by decide), H 3 _ _ (by decide),
    H 7 _ _ (by decide)]
  by_contra! h
  have := lower_bound_of_rep hcop (by omega : 0 < reps u)
  omega

/-- At a first represented base under divisibility, only primitive solutions count. -/
def H1 : Prop := ∀ N : ℕ, 4097 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d = 0) →
  let W := ((Finset.Icc 1 N).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = N^6)
  (W.filter (fun s => N.gcd (s.gcd id) = 1)).card ≠ 6

/-- With inherited representations, the primitive counts over divisors must
avoid six at a least counterexample whose primitive bases have LCM equal to N. -/
def H2 : Prop := ∀ N : ℕ, 4097 ≤ N → N.Coprime 42 →
  (∀ d : ℕ, d ∣ N → d < N → reps d ≤ 5) →
  (∃ d : ℕ, d ∣ N ∧ d < N ∧ 0 < reps d) →
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  (W N).lcm (fun s => N / N.gcd (s.gcd id)) = N →
  (∑ d ∈ N.divisors, ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card) ≠ 6

theorem main : H1 → H2 → OMA.R_oeis_a350430_R1.H2 := by
  intro h1 h2 N _ he
  obtain ⟨n, hpos, hn, eq, hsmall⟩ := least_counterexample ⟨N, he⟩
  have hi := lower_bound_of_rep hn (by omega : 0 < reps n)
  let W (d : ℕ) := ((Finset.Icc 1 d).powersetCard 6).filter (fun s => ∑ x ∈ s, x^6 = d^6)
  let prim (d : ℕ) := ((W d).filter (fun s => d.gcd (s.gcd id) = 1)).card
  have total : (∑ d ∈ n.divisors, prim d) = 6 :=
    (reps_primitive_divisor_sum n hpos).symm.trans eq
  by_cases hd : ∃ d : ℕ, d ∣ n ∧ d < n ∧ 0 < reps d
  · let L := (W n).lcm (fun s => n / n.gcd (s.gcd id))
    have ⟨hdiv, hcount⟩ : L ∣ n ∧ reps L = reps n := by
      simpa only [primitive_base n hpos] using denominator_lcm n hpos
    have hL : L = n := by
      have hle := Nat.le_of_dvd hpos hdiv
      by_contra! hh
      have := hsmall L hdiv (by omega)
      omega
    exact h2 n hi hn hsmall hd hL total
  · have zero (d : ℕ) (hv : d ∣ n) (hlt : d < n) : reps d = 0 := by
      by_contra! h
      exact hd ⟨d, hv, hlt, by omega⟩
    have only : (∑ d ∈ n.divisors, prim d) = prim n := by
      apply Finset.sum_eq_single n
      · intro d hd' hdn
        obtain ⟨hv,_⟩ := Nat.mem_divisors.mp hd'
        have hz := zero d hv (_root_.lt_of_le_of_ne (Nat.le_of_dvd hpos hv) hdn)
        have hle : prim d ≤ reps d := Finset.card_filter_le _ _
        omega
      · intro h
        exact (h (Nat.mem_divisors.mpr ⟨dvd_rfl, hpos.ne'⟩)).elim
    exact h1 n hi hn zero (only.symm.trans total)

end OMA.R_oeis_a350430_R1_H2_R1
