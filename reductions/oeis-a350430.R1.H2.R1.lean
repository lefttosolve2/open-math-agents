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

private theorem count_small_units (ys : List ℕ) {p m : ℕ}
    (md : 1 < m) (res : ∀ x : ℕ, x^6%m=if p∣x then 0 else 1) :
    (ys.map (·^6)).sum ≡ (ys.filter (fun t => !(p∣t))).length [MOD m] := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    by_cases d : p∣x
    · have e : x^6 ≡ 0 [MOD m] := by simpa [Nat.ModEq,d] using res x
      simpa [d] using e.add ih
    · have e : x^6 ≡ 1 [MOD m] := by simpa [Nat.ModEq,d,Nat.mod_eq_of_lt md] using res x
      simpa [d,Nat.add_comm] using e.add ih

private theorem unit_count {p m n k : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) {xs : List ℕ}
    (size : xs.length < m) (eq : (xs.map (·^6)).sum ≡ n [MOD p^(k+6)]) :
    n%m = (xs.filter (fun t => !(p∣t))).length := by
  obtain ⟨_,mb,div,res⟩ := parameters h
  have c := (count_small_units xs (by omega) res).symm.trans (eq.of_dvd (div.trans (pow_dvd_pow p (by omega : 6≤k+6))))
  have le := List.length_filter_le (fun t : ℕ => !(p∣t)) xs
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show (xs.filter (fun t => !(p∣t))).length < m by omega)] using c.symm

/-- At a precision of at least six digits, either the unit count is 1,...,r or
every summand has a factor p and division removes one block of six digits. -/
theorem block_test_of_lt {p m r k n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r < m) :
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
theorem soluble_all_iff_of_lt {p m r n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r < m) :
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
      have down (k : ℕ) := ((block_test_of_lt h hr).mp (all (k+6))).resolve_left good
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
    · have high := (block_test_of_lt (k:=k) h hr).mpr (Or.inl ⟨d,c⟩)
      obtain ⟨xs,len,eq⟩ := high
      refine ⟨xs.map (p^j*·),by simpa using len,?_⟩
      rw [scale,←pow_mul,mul_comm j]
      exact (eq.of_dvd (pow_dvd_pow p (by omega : k≤k+6))).mul_left _

theorem block_test {p m r k n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r≤6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    soluble p r (k+6) n ↔ (0<n%m ∧ n%m≤r) ∨
      (p^6∣n ∧ soluble p r k (n/p^6)) :=
  block_test_of_lt h (lt_of_le_of_lt hr (parameters h).2.1)

theorem soluble_all_iff {p m r n : ℕ} (h : ((p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))) (hr : r ≤ 6) :
    let soluble (p r k n : ℕ) : Prop :=
      ∃ xs : List ℕ, xs.length = r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ k, soluble p r k n) ↔ n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r :=
  soluble_all_iff_of_lt h (lt_of_le_of_lt hr (parameters h).2.1)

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

/-- The sum of two elements of a sufficiently large multiplicatively closed
set meets every test set of equal cardinality. -/
theorem two_sums_meet_of_large (H : Finset (ZMod p))
    (closed : ∀ u∈H, ∀ v∈H, u*v∈H)
    (large : (p:ℝ)^3 < (H.card:ℝ)^4) (M : Finset (ZMod p)) (cm : M.card=H.card) :
    ∃ x∈H, ∃ y∈H, ∃ t∈M, x+y=t := by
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
  have zero (a) (ha : a∈H) (t) (ht : t∈M) : hits a t=0 := by
    apply sum_eq_zero
    intro w _
    apply if_neg
    intro eq
    exact none ⟨w.1.val,w.1.property,a*w.2.val,closed a ha _ w.2.property,
      t,ht,eq.symm⟩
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

/-- A multiplicatively closed set covers the field by three summands if its
fourth power in size exceeds the cube of the field size. -/
theorem three_sums_of_large (H : Finset (ZMod p))
    (closed : ∀ u∈H, ∀ v∈H, u*v∈H)
    (large : (p:ℝ)^3 < (H.card:ℝ)^4) (n : ZMod p) :
    ∃ x∈H, ∃ y∈H, ∃ z∈H, x+y+z=n := by
  classical
  let M := H.image (fun z => n-z)
  have cm : M.card=H.card := card_image_of_injective _ (fun u v h => by simpa using h)
  obtain ⟨x,hx,y,hy,t,ht,eq⟩ := two_sums_meet_of_large H closed large M cm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact ⟨x,hx,y,hy,z,hz,by linear_combination eq⟩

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

private theorem sixth_image_large {p : ℕ} [Fact p.Prime] (large : 1297 < p) :
    let H : Finset (ZMod p) := (univ.erase 0).image (fun x : ZMod p => x^6)
    (∀ u∈H, ∀ v∈H, u*v∈H) ∧ (p:ℝ)^3 < (H.card:ℝ)^4 := by
  classical
  intro H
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
  exact ⟨closed,size_criterion _ _ size large⟩

/-- Every target at a prime greater than 1297 is a sum of exactly three
nonzero sixth powers. -/
theorem three_unit_sixths_of_large {p : ℕ} (hp : p.Prime) (large : 1297 < p) (n : ZMod p) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x^6+y^6+z^6=n := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  let H : Finset (ZMod p) := (univ.erase 0).image (fun x : ZMod p => x^6)
  obtain ⟨closed,room⟩ := sixth_image_large (p:=p) large
  obtain ⟨u,hu,v,hv,w,hw,eq⟩ := three_sums_of_large H closed room n
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact ⟨x,y,z,(mem_erase.mp hx).1,(mem_erase.mp hy).1,(mem_erase.mp hz).1,eq⟩

/-- Every nonzero target at a prime greater than 1297 is already a sum
of two nonzero sixth powers. -/
theorem two_unit_sixths_of_large {p : ℕ} (hp : p.Prime) (large : 1297 < p)
    {n : ZMod p} (nz : n≠0) : ∃ x y : ZMod p, x≠0 ∧ y≠0 ∧ x^6+y^6=n := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  let H : Finset (ZMod p) := (univ.erase 0).image (fun x : ZMod p => x^6)
  let M := H.image (n*·)
  have cm : M.card=H.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ nz h)
  obtain ⟨closed,room⟩ := sixth_image_large (p:=p) large
  obtain ⟨a,ha,b,hb,t,ht,eq⟩ := two_sums_meet_of_large H closed room M cm
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have zn := (mem_erase.mp hz).1
  refine ⟨x/z,y/z,div_ne_zero (mem_erase.mp hx).1 zn,div_ne_zero (mem_erase.mp hy).1 zn,?_⟩
  rw [div_pow,div_pow,←add_div,eq,mul_div_cancel_right₀ _ (pow_ne_zero _ zn)]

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

/-- Six consecutive powers of a primitive root test all nonzero targets for two
sixth powers. Scaling both summands preserves the nonzero first summand. -/
theorem binary_of_cover {p g : ℕ} (hp : p.Prime)
    (root : IsPrimitiveRoot (g : ZMod p) (p-1))
    (at_cosets : ∀ i : ℕ, i<6 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=(g : ZMod p)^i)
    {n : ZMod p} (hn : n≠0) : ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n := by
  let : Fact p.Prime := ⟨hp⟩
  have pos := Nat.sub_ne_zero_of_lt hp.one_lt
  have : NeZero (p-1) := ⟨pos⟩
  obtain ⟨k, _, rep⟩ := root.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  obtain ⟨x, y, hx, eq⟩ := at_cosets (k%6) (Nat.mod_lt _ (by decide))
  let t : ZMod p := (g : ZMod p)^(k/6)
  refine ⟨t*x, t*y, mul_ne_zero (pow_ne_zero _ (root.ne_zero pos)) hx, ?_⟩
  calc
    (t*x)^6+(t*y)^6 = t^6*(x^6+y^6) := by ring
    _ = (g : ZMod p)^k := by rw [eq]; dsimp [t]; rw [←pow_mul, ←pow_add]; congr 1; omega
    _ = n := rep

private theorem ordinary_field_sound (row : ℕ × ℕ × List (ℕ × ℕ × ℕ)) {q : ℕ} (eq : row.1=q)
    (hq : q.Prime) (top : q≤1297) (n : ZMod q) :
  let divisors (q : ℕ) := (List.range 37).flatMap (fun d =>
    if 0<d ∧ (q-1)%d=0 then [d,(q-1)/d] else [])
  let ok (v : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
    let q := v.1
    let g := v.2.1
    0<g && g<q &&
      (divisors q).all (fun d => d≤1 || g^((q-1)/d)%q != 1) &&
      (List.range 7).all fun i =>
        let t := v.2.2[i]!
        0<t.1 && t.1<q && (t.1^6+t.2.1^6+t.2.2^6)%q == (if i=0 then 0 else g^(i-1)%q) &&
          (i==0 || ([37,43,61,73,109]:List ℕ).contains q || t.2.2==0)
  ok row →
  (∃ x y z : ZMod q, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (q∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod q, x≠0 ∧ x^6+y^6=n) := by
  intro divisors ok good
  subst q
  let q := row.1
  let g := row.2.1
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨⟨⟨pos,small⟩,divs⟩,wits⟩ := show
    ((0<g ∧ g<q) ∧ (divisors q).all (fun d => d≤1 || g^((q-1)/d)%q != 1)) ∧
    (List.range 7).all (fun i => let t := row.2.2[i]!
      0<t.1 && t.1<q && (t.1^6+t.2.1^6+t.2.2^6)%q == (if i=0 then 0 else g^(i-1)%q) &&
        (i==0 || ([37,43,61,73,109]:List ℕ).contains q || t.2.2==0)) by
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
      x≠0 ∧ x^6+y^6+z^6=(if i=0 then 0 else (g:ZMod q)^(i-1)) ∧
      (i≠0 → q∉([37,43,61,73,109]:List ℕ) → z=0) := by
    let t := row.2.2[i]!
    have ck := List.all_eq_true.mp wits i (List.mem_range.mpr bound)
    change (((0<t.1 && t.1<q) && (t.1^6+t.2.1^6+t.2.2^6)%q == _) &&
      (i==0 || ([37,43,61,73,109]:List ℕ).contains q || t.2.2==0)) = true at ck
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ck
    obtain ⟨ck,last⟩ := ck
    refine ⟨t.1,t.2.1,t.2.2,?_,?_,?_⟩
    · rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun dv => (Nat.not_le_of_lt ck.1.2) (Nat.le_of_dvd ck.1.1 dv)
    · have congr : t.1^6+t.2.1^6+t.2.2^6 ≡ (if i=0 then 0 else g^(i-1)) [MOD q] := by
        by_cases e : i=0 <;> simpa [Nat.ModEq,e] using ck.2
      have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr congr
      split at * <;> push_cast at cast <;> exact cast
    · intro ne regular
      have zero : t.2.2=0 := by simpa [ne,regular] using last
      simp only [zero, Nat.cast_zero]
  constructor
  · apply cover_six_cosets hq pos small test _ _ n
    · obtain ⟨x,y,z,hx,h,_⟩ := wit 0 (by decide)
      exact ⟨x,y,z,hx,by simpa using h⟩
    · intro i bound
      obtain ⟨x,y,z,hx,h,_⟩ := wit (i+1) (by omega)
      exact ⟨x,y,z,hx,by simpa using h⟩
  · intro regular nonzero
    apply binary_of_cover hq (generator hq pos small test) _ nonzero
    intro i bound
    obtain ⟨x,y,z,hx,h,last⟩ := wit (i+1) (by omega)
    rw [last (by omega) regular] at h
    exact ⟨x,y,hx,by simpa using h⟩

private theorem ordinary_field_chunk (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) (keys : List ℕ) (a b : ℕ)
    {p : ℕ} (hp : p.Prime) (hi : p≤1297) (fit : a≤p ∧ p<a+b)
    (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p)
    (projection : rows.map Prod.fst = keys)
    (coverage : keys = (List.range' a b).filter (fun q => ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => q==d || q%d != 0) && decide (5≤q) && decide (q≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains q)) :
  let divisors (q : ℕ) := (List.range 37).flatMap (fun d =>
    if 0<d ∧ (q-1)%d=0 then [d,(q-1)/d] else [])
  let ok (v : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
    let q := v.1
    let g := v.2.1
    0<g && g<q &&
      (divisors q).all (fun d => d≤1 || g^((q-1)/d)%q != 1) &&
      (List.range 7).all fun i =>
        let t := v.2.2[i]!
        0<t.1 && t.1<q && (t.1^6+t.2.1^6+t.2.2^6)%q == (if i=0 then 0 else g^(i-1)%q) &&
          (i==0 || ([37,43,61,73,109]:List ℕ).contains q || t.2.2==0)
  rows.all ok →
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  intro divisors ok validated
  have mem : p∈rows.map Prod.fst := by
    rw [projection,coverage]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr fit,passed⟩
  obtain ⟨row,hr,e⟩ := List.mem_map.mp mem
  exact ordinary_field_sound row e hp hi n (List.all_eq_true.mp validated row hr)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [0, 59). -/
private theorem ordinary_field_block_0 {p : ℕ} (hp : p.Prime)
    (fit : 0≤p ∧ p<59) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (5,2,[(1,0,2),(1,0,0),(1,1,0),(2,0,0),(2,2,0),(1,0,0),(1,1,0)]),
    (11,2,[(1,1,2),(1,0,0),(1,1,0),(1,3,0),(4,4,0),(1,4,0),(1,2,0)]),
    (17,3,[(1,0,4),(1,0,0),(1,5,0),(2,2,0),(5,6,0),(2,0,0),(2,7,0)]),
    (23,5,[(1,2,7),(1,0,0),(3,6,0),(1,1,0),(4,5,0),(4,4,0),(2,4,0)]),
    (29,2,[(1,0,12),(1,0,0),(1,1,0),(3,0,0),(3,3,0),(9,0,0),(4,7,0)]),
    (37,2,[(1,0,6),(1,0,0),(1,0,1),(3,3,3),(6,6,9),(1,3,3),(5,5,9)]),
    (41,6,[(1,0,9),(1,0,0),(4,10,0),(3,5,0),(3,7,0),(11,11,0),(2,5,0)]),
    (43,3,[(1,1,3),(1,0,0),(1,1,1),(1,5,10),(4,0,5),(1,2,5),(1,4,5)]),
    (47,5,[(1,5,8),(1,0,0),(3,10,0),(1,3,0),(3,4,0),(4,4,0),(10,14,0)]),
    (53,2,[(1,0,23),(1,0,0),(1,1,0),(4,7,0),(4,13,0),(1,4,0),(6,6,0)])]
  apply ordinary_field_chunk rows [5,11,17,23,29,37,41,43,47,53] 0 59 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [59, 109). -/
private theorem ordinary_field_block_1 {p : ℕ} (hp : p.Prime)
    (fit : 59≤p ∧ p<109) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (59,2,[(1,1,27),(1,0,0),(1,1,0),(1,7,0),(3,6,0),(8,10,0),(4,8,0)]),
    (61,2,[(1,0,11),(1,0,0),(1,0,1),(1,0,2),(1,7,8),(3,11,16),(1,3,12)]),
    (71,7,[(1,2,9),(1,0,0),(5,7,0),(4,0,0),(3,11,0),(4,6,0),(4,7,0)]),
    (73,5,[(1,0,3),(1,0,0),(1,1,5),(1,0,14),(1,14,21),(1,2,13),(1,6,13)]),
    (83,2,[(1,1,38),(1,0,0),(1,1,0),(12,20,0),(9,10,0),(10,0,0),(10,10,0)]),
    (89,3,[(1,0,34),(1,0,0),(1,4,0),(2,12,0),(7,19,0),(2,3,0),(1,2,0)]),
    (97,5,[(1,0,6),(1,0,0),(9,10,0),(12,13,0),(3,9,0),(26,26,0),(4,6,0)]),
    (101,2,[(1,0,10),(1,0,0),(1,1,0),(4,8,0),(3,14,0),(3,6,0),(8,17,0)]),
    (103,5,[(1,4,7),(1,0,0),(3,6,0),(2,2,0),(3,12,0),(10,17,0),(1,17,0)]),
    (107,2,[(1,1,23),(1,0,0),(1,1,0),(1,5,0),(6,6,0),(9,16,0),(5,22,0)])]
  apply ordinary_field_chunk rows [59,61,71,73,83,89,97,101,103,107] 59 50 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [109, 173). -/
private theorem ordinary_field_block_2 {p : ℕ} (hp : p.Prime)
    (fit : 109≤p ∧ p<173) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (109,6,[(1,0,8),(1,0,0),(1,1,6),(1,1,10),(1,1,20),(2,8,10),(1,4,18)]),
    (113,3,[(1,0,15),(1,0,0),(6,7,0),(9,14,0),(4,15,0),(8,8,0),(1,7,0)]),
    (127,3,[(1,3,4),(1,0,0),(1,10,0),(1,16,0),(4,15,0),(9,16,0),(8,18,0)]),
    (131,2,[(1,8,25),(1,0,0),(1,1,0),(15,26,0),(11,26,0),(12,16,0),(13,14,0)]),
    (137,3,[(1,0,37),(1,0,0),(2,6,0),(16,17,0),(14,21,0),(8,9,0),(10,12,0)]),
    (149,2,[(1,5,6),(1,0,0),(1,1,0),(8,11,0),(3,12,0),(17,0,0),(17,17,0)]),
    (151,6,[(1,2,30),(1,0,0),(6,20,0),(2,39,0),(1,2,0),(6,15,0),(6,10,0)]),
    (157,5,[(1,0,22),(1,0,0),(1,21,0),(2,15,0),(4,8,0),(1,9,0),(10,17,0)]),
    (163,2,[(1,3,21),(1,0,0),(1,1,0),(4,24,0),(4,12,0),(4,10,0),(8,18,0)]),
    (167,5,[(1,11,34),(1,0,0),(1,10,0),(11,0,0),(2,3,0),(3,6,0),(5,11,0)])]
  apply ordinary_field_chunk rows [109,113,127,131,137,149,151,157,163,167] 109 64 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [173, 233). -/
private theorem ordinary_field_block_3 {p : ℕ} (hp : p.Prime)
    (fit : 173≤p ∧ p<233) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (173,2,[(1,3,23),(1,0,0),(1,1,0),(4,10,0),(2,4,0),(14,15,0),(4,19,0)]),
    (179,2,[(1,1,11),(1,0,0),(1,1,0),(4,23,0),(5,17,0),(15,29,0),(17,18,0)]),
    (181,2,[(1,0,7),(1,0,0),(1,1,0),(3,7,0),(8,17,0),(2,17,0),(3,12,0)]),
    (191,19,[(1,3,40),(1,0,0),(4,14,0),(4,4,0),(16,26,0),(14,14,0),(4,12,0)]),
    (193,5,[(1,3,20),(1,0,0),(11,28,0),(10,15,0),(1,22,0),(29,29,0),(2,24,0)]),
    (197,2,[(1,0,14),(1,0,0),(1,1,0),(2,11,0),(21,21,0),(23,24,0),(15,17,0)]),
    (199,3,[(1,19,21),(1,0,0),(11,18,0),(4,19,0),(5,16,0),(12,19,0),(3,9,0)]),
    (211,2,[(1,4,12),(1,0,0),(1,1,0),(10,38,0),(3,12,0),(5,11,0),(19,23,0)]),
    (227,2,[(1,9,31),(1,0,0),(1,1,0),(12,17,0),(18,26,0),(20,30,0),(8,21,0)]),
    (229,6,[(1,0,18),(1,0,0),(11,16,0),(5,31,0),(28,28,0),(26,28,0),(4,14,0)])]
  apply ordinary_field_chunk rows [173,179,181,191,193,197,199,211,227,229] 173 60 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [233, 283). -/
private theorem ordinary_field_block_4 {p : ℕ} (hp : p.Prime)
    (fit : 233≤p ∧ p<283) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (233,3,[(1,11,28),(1,0,0),(7,8,0),(30,31,0),(1,20,0),(8,11,0),(6,15,0)]),
    (239,7,[(1,23,35),(1,0,0),(9,20,0),(9,9,0),(10,14,0),(11,12,0),(15,34,0)]),
    (241,7,[(1,0,4),(1,0,0),(1,3,0),(7,22,0),(7,13,0),(4,38,0),(1,8,0)]),
    (251,6,[(1,16,16),(1,0,0),(11,11,0),(10,20,0),(35,35,0),(11,14,0),(1,15,0)]),
    (257,3,[(1,0,16),(1,0,0),(7,11,0),(5,20,0),(26,33,0),(21,0,0),(1,22,0)]),
    (263,5,[(1,6,33),(1,0,0),(11,18,0),(6,16,0),(12,21,0),(9,9,0),(25,32,0)]),
    (269,2,[(1,4,28),(1,0,0),(1,1,0),(14,30,0),(17,23,0),(6,9,0),(11,37,0)]),
    (271,6,[(1,13,23),(1,0,0),(7,23,0),(1,7,0),(4,42,0),(5,11,0),(1,3,0)]),
    (277,5,[(1,0,35),(1,0,0),(2,4,0),(4,13,0),(7,7,0),(13,30,0),(37,39,0)]),
    (281,3,[(1,4,33),(1,0,0),(1,20,0),(15,0,0),(3,14,0),(13,15,0),(24,38,0)])]
  apply ordinary_field_chunk rows [233,239,241,251,257,263,269,271,277,281] 233 50 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [283, 353). -/
private theorem ordinary_field_block_5 {p : ℕ} (hp : p.Prime)
    (fit : 283≤p ∧ p<353) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (283,3,[(1,1,27),(1,0,0),(4,18,0),(4,15,0),(5,9,0),(40,49,0),(16,20,0)]),
    (293,2,[(1,3,33),(1,0,0),(1,1,0),(4,20,0),(6,9,0),(4,14,0),(5,17,0)]),
    (307,5,[(2,5,5),(1,0,0),(1,15,0),(1,9,0),(9,10,0),(6,39,0),(1,14,0)]),
    (311,17,[(1,12,17),(1,0,0),(5,9,0),(19,0,0),(10,47,0),(5,26,0),(4,13,0)]),
    (313,10,[(1,0,25),(1,0,0),(5,23,0),(2,13,0),(17,26,0),(6,10,0),(53,65,0)]),
    (317,2,[(1,9,13),(1,0,0),(1,1,0),(12,24,0),(11,24,0),(14,15,0),(4,6,0)]),
    (331,3,[(1,2,39),(1,0,0),(13,13,0),(39,47,0),(7,49,0),(6,26,0),(15,25,0)]),
    (337,10,[(1,3,17),(1,0,0),(4,8,0),(2,7,0),(12,18,0),(14,14,0),(8,51,0)]),
    (347,2,[(1,4,26),(1,0,0),(1,1,0),(1,15,0),(34,38,0),(7,0,0),(7,7,0)]),
    (349,2,[(1,0,24),(1,0,0),(1,1,0),(2,12,0),(8,15,0),(6,27,0),(1,3,0)])]
  apply ordinary_field_chunk rows [283,293,307,311,313,317,331,337,347,349] 283 70 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [353, 419). -/
private theorem ordinary_field_block_6 {p : ℕ} (hp : p.Prime)
    (fit : 353≤p ∧ p<419) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (353,3,[(1,5,31),(1,0,0),(12,14,0),(18,20,0),(12,36,0),(6,15,0),(10,38,0)]),
    (359,7,[(1,5,29),(1,0,0),(10,12,0),(17,17,0),(12,25,0),(21,21,0),(2,14,0)]),
    (367,6,[(1,27,34),(1,0,0),(7,14,0),(38,42,0),(11,14,0),(3,23,0),(12,29,0)]),
    (373,2,[(2,0,27),(1,0,0),(1,1,0),(14,18,0),(5,16,0),(26,33,0),(1,6,0)]),
    (379,2,[(2,9,19),(1,0,0),(1,1,0),(10,24,0),(12,20,0),(61,63,0),(20,27,0)]),
    (383,5,[(1,4,12),(1,0,0),(6,45,0),(12,18,0),(21,34,0),(25,27,0),(5,14,0)]),
    (389,2,[(2,4,17),(1,0,0),(1,1,0),(12,26,0),(21,27,0),(3,5,0),(41,45,0)]),
    (397,5,[(1,2,3),(1,0,0),(9,11,0),(8,15,0),(1,8,0),(9,33,0),(29,40,0)]),
    (401,3,[(1,0,20),(1,0,0),(28,46,0),(20,24,0),(13,31,0),(11,12,0),(10,40,0)]),
    (409,21,[(2,0,25),(1,0,0),(21,52,0),(3,26,0),(5,24,0),(4,13,0),(13,16,0)])]
  apply ordinary_field_chunk rows [353,359,367,373,379,383,389,397,401,409] 353 66 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [419, 467). -/
private theorem ordinary_field_block_7 {p : ℕ} (hp : p.Prime)
    (fit : 419≤p ∧ p<467) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (419,2,[(1,8,9),(1,0,0),(1,1,0),(38,43,0),(17,33,0),(7,14,0),(5,7,0)]),
    (421,2,[(1,0,29),(1,0,0),(1,1,0),(15,17,0),(9,26,0),(4,24,0),(23,47,0)]),
    (431,7,[(2,25,38),(1,0,0),(17,24,0),(3,22,0),(11,27,0),(3,20,0),(16,23,0)]),
    (433,5,[(1,1,19),(1,0,0),(1,33,0),(22,38,0),(15,19,0),(2,40,0),(27,42,0)]),
    (439,15,[(2,14,37),(1,0,0),(19,21,0),(53,65,0),(14,50,0),(6,73,0),(29,42,0)]),
    (443,2,[(1,10,40),(1,0,0),(1,1,0),(11,0,0),(5,8,0),(17,60,0),(14,19,0)]),
    (449,3,[(1,4,15),(1,0,0),(13,15,0),(9,26,0),(11,22,0),(9,11,0),(13,26,0)]),
    (457,13,[(1,0,18),(1,0,0),(20,43,0),(47,52,0),(66,70,0),(18,26,0),(49,52,0)]),
    (461,2,[(1,9,10),(1,0,0),(1,1,0),(6,19,0),(11,17,0),(8,22,0),(7,11,0)]),
    (463,3,[(1,8,32),(1,0,0),(8,9,0),(24,47,0),(11,28,0),(7,13,0),(12,27,0)])]
  apply ordinary_field_chunk rows [419,421,431,433,439,443,449,457,461,463] 419 48 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [467, 547). -/
private theorem ordinary_field_block_8 {p : ℕ} (hp : p.Prime)
    (fit : 467≤p ∧ p<547) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (467,2,[(1,12,32),(1,0,0),(1,1,0),(11,16,0),(9,32,0),(12,25,0),(19,41,0)]),
    (479,13,[(1,5,39),(1,0,0),(37,46,0),(25,32,0),(1,17,0),(17,27,0),(3,5,0)]),
    (487,3,[(1,11,18),(1,0,0),(10,27,0),(7,45,0),(2,36,0),(9,38,0),(1,3,0)]),
    (491,2,[(1,1,33),(1,0,0),(1,1,0),(21,50,0),(34,35,0),(34,40,0),(22,24,0)]),
    (499,7,[(1,6,6),(1,0,0),(1,9,0),(12,33,0),(9,16,0),(5,6,0),(28,38,0)]),
    (503,5,[(1,8,31),(1,0,0),(12,27,0),(15,26,0),(16,23,0),(36,43,0),(21,38,0)]),
    (509,2,[(1,5,28),(1,0,0),(1,1,0),(14,34,0),(2,24,0),(12,18,0),(7,13,0)]),
    (521,3,[(1,16,25),(1,0,0),(1,15,0),(4,8,0),(21,22,0),(8,0,0),(22,66,0)]),
    (523,2,[(1,2,5),(1,0,0),(1,1,0),(28,37,0),(5,9,0),(7,13,0),(75,91,0)]),
    (541,2,[(1,15,36),(1,0,0),(1,1,0),(10,17,0),(1,13,0),(31,33,0),(30,47,0)])]
  apply ordinary_field_chunk rows [467,479,487,491,499,503,509,521,523,541] 467 80 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [547, 607). -/
private theorem ordinary_field_block_9 {p : ℕ} (hp : p.Prime)
    (fit : 547≤p ∧ p<607) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (547,2,[(1,2,37),(1,0,0),(1,1,0),(9,50,0),(21,29,0),(10,22,0),(17,22,0)]),
    (557,2,[(2,5,12),(1,0,0),(1,1,0),(5,15,0),(1,34,0),(4,16,0),(10,13,0)]),
    (563,2,[(1,1,38),(1,0,0),(1,1,0),(4,20,0),(29,36,0),(4,5,0),(30,61,0)]),
    (569,3,[(1,1,6),(1,0,0),(48,52,0),(9,40,0),(13,30,0),(10,15,0),(1,52,0)]),
    (571,3,[(3,11,16),(1,0,0),(15,17,0),(22,66,0),(15,38,0),(49,56,0),(2,10,0)]),
    (577,5,[(1,0,24),(1,0,0),(2,7,0),(1,9,0),(4,15,0),(9,9,0),(9,32,0)]),
    (587,2,[(1,6,38),(1,0,0),(1,1,0),(7,8,0),(30,30,0),(35,42,0),(3,15,0)]),
    (593,3,[(1,25,29),(1,0,0),(20,28,0),(2,4,0),(31,36,0),(3,4,0),(15,23,0)]),
    (599,7,[(2,3,18),(1,0,0),(18,53,0),(19,23,0),(28,29,0),(44,44,0),(63,65,0)]),
    (601,7,[(1,0,5),(1,0,0),(16,38,0),(9,40,0),(4,7,0),(4,8,0),(4,28,0)])]
  apply ordinary_field_chunk rows [547,557,563,569,571,577,587,593,599,601] 547 60 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [607, 661). -/
private theorem ordinary_field_block_10 {p : ℕ} (hp : p.Prime)
    (fit : 607≤p ∧ p<661) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (607,3,[(1,10,11),(1,0,0),(15,44,0),(2,13,0),(19,28,0),(19,34,0),(32,53,0)]),
    (613,2,[(1,0,35),(1,0,0),(1,1,0),(12,26,0),(21,26,0),(16,29,0),(3,44,0)]),
    (617,3,[(2,3,20),(1,0,0),(22,27,0),(23,23,0),(19,37,0),(18,54,0),(7,20,0)]),
    (619,2,[(1,9,35),(1,0,0),(1,1,0),(24,35,0),(17,24,0),(17,20,0),(1,18,0)]),
    (631,3,[(1,10,23),(1,0,0),(11,13,0),(27,33,0),(26,54,0),(19,52,0),(22,34,0)]),
    (641,3,[(1,5,33),(1,0,0),(16,21,0),(16,19,0),(8,9,0),(1,31,0),(26,30,0)]),
    (643,11,[(1,1,35),(1,0,0),(15,34,0),(5,23,0),(30,77,0),(6,10,0),(23,71,0)]),
    (647,5,[(3,4,25),(1,0,0),(3,19,0),(30,55,0),(1,27,0),(26,28,0),(13,23,0)]),
    (653,2,[(1,15,36),(1,0,0),(1,1,0),(14,32,0),(7,9,0),(3,42,0),(47,47,0)]),
    (659,2,[(1,1,40),(1,0,0),(1,1,0),(4,8,0),(7,27,0),(49,71,0),(10,16,0)])]
  apply ordinary_field_chunk rows [607,613,617,619,631,641,643,647,653,659] 607 54 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [661, 739). -/
private theorem ordinary_field_block_11 {p : ℕ} (hp : p.Prime)
    (fit : 661≤p ∧ p<739) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (661,2,[(4,34,37),(1,0,0),(1,1,0),(3,43,0),(5,12,0),(27,33,0),(5,36,0)]),
    (673,5,[(1,0,16),(1,0,0),(11,25,0),(19,59,0),(11,43,0),(59,60,0),(28,38,0)]),
    (677,2,[(1,0,26),(1,0,0),(1,1,0),(8,48,0),(26,31,0),(8,38,0),(14,34,0)]),
    (683,5,[(1,1,4),(1,0,0),(1,16,0),(4,37,0),(24,36,0),(31,50,0),(22,22,0)]),
    (691,3,[(1,10,37),(1,0,0),(15,18,0),(44,55,0),(6,6,0),(1,26,0),(2,7,0)]),
    (701,2,[(2,6,33),(1,0,0),(1,1,0),(35,52,0),(32,43,0),(27,32,0),(14,63,0)]),
    (709,2,[(1,5,29),(1,0,0),(1,1,0),(11,23,0),(3,20,0),(38,45,0),(14,18,0)]),
    (719,11,[(1,16,18),(1,0,0),(1,3,0),(23,25,0),(42,65,0),(1,23,0),(6,37,0)]),
    (727,5,[(1,2,34),(1,0,0),(1,9,0),(3,30,0),(6,14,0),(7,30,0),(76,79,0)]),
    (733,6,[(2,0,27),(1,0,0),(9,21,0),(7,33,0),(7,35,0),(42,70,0),(36,44,0)])]
  apply ordinary_field_chunk rows [661,673,677,683,691,701,709,719,727,733] 661 78 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [739, 811). -/
private theorem ordinary_field_block_12 {p : ℕ} (hp : p.Prime)
    (fit : 739≤p ∧ p<811) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (739,3,[(1,1,21),(1,0,0),(18,45,0),(26,59,0),(20,20,0),(15,19,0),(32,54,0)]),
    (743,5,[(1,6,26),(1,0,0),(32,47,0),(15,22,0),(18,38,0),(16,30,0),(1,26,0)]),
    (751,3,[(6,19,34),(1,0,0),(17,32,0),(4,10,0),(1,90,0),(14,46,0),(10,36,0)]),
    (757,2,[(1,3,9),(1,0,0),(1,1,0),(1,10,0),(8,52,0),(24,40,0),(20,24,0)]),
    (761,6,[(1,0,39),(1,0,0),(7,38,0),(22,0,0),(9,11,0),(34,71,0),(30,43,0)]),
    (769,11,[(1,0,19),(1,0,0),(19,31,0),(50,50,0),(45,74,0),(5,11,0),(23,26,0)]),
    (773,2,[(1,7,27),(1,0,0),(1,1,0),(28,49,0),(14,51,0),(25,27,0),(28,34,0)]),
    (787,2,[(4,13,24),(1,0,0),(1,1,0),(13,39,0),(14,24,0),(4,53,0),(15,18,0)]),
    (797,2,[(1,6,16),(1,0,0),(1,1,0),(15,20,0),(12,27,0),(6,27,0),(81,88,0)]),
    (809,3,[(1,2,26),(1,0,0),(2,31,0),(15,19,0),(79,89,0),(57,63,0),(9,13,0)])]
  apply ordinary_field_chunk rows [739,743,751,757,761,769,773,787,797,809] 739 72 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [811, 877). -/
private theorem ordinary_field_block_13 {p : ℕ} (hp : p.Prime)
    (fit : 811≤p ∧ p<877) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (811,3,[(1,2,20),(1,0,0),(16,36,0),(24,34,0),(19,46,0),(12,26,0),(13,18,0)]),
    (821,2,[(1,18,38),(1,0,0),(1,1,0),(6,14,0),(1,12,0),(6,39,0),(25,36,0)]),
    (823,3,[(5,14,18),(1,0,0),(11,16,0),(3,18,0),(44,48,0),(25,28,0),(12,18,0)]),
    (827,2,[(1,10,34),(1,0,0),(1,1,0),(9,52,0),(37,88,0),(39,72,0),(47,53,0)]),
    (829,2,[(1,5,25),(1,0,0),(1,1,0),(30,34,0),(16,38,0),(4,28,0),(31,50,0)]),
    (839,11,[(1,28,31),(1,0,0),(18,29,0),(41,42,0),(22,32,0),(7,7,0),(23,24,0)]),
    (853,2,[(1,2,7),(1,0,0),(1,1,0),(6,20,0),(25,32,0),(26,28,0),(22,72,0)]),
    (857,3,[(1,8,20),(1,0,0),(8,9,0),(19,0,0),(13,26,0),(8,25,0),(9,11,0)]),
    (859,2,[(1,24,35),(1,0,0),(1,1,0),(2,25,0),(10,67,0),(8,64,0),(52,57,0)]),
    (863,5,[(1,21,35),(1,0,0),(1,12,0),(33,45,0),(22,58,0),(11,27,0),(45,55,0)])]
  apply ordinary_field_chunk rows [811,821,823,827,829,839,853,857,859,863] 811 66 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [877, 947). -/
private theorem ordinary_field_block_14 {p : ℕ} (hp : p.Prime)
    (fit : 877≤p ∧ p<947) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (877,2,[(1,19,21),(1,0,0),(1,1,0),(7,45,0),(9,32,0),(30,55,0),(29,48,0)]),
    (881,3,[(4,17,33),(1,0,0),(36,43,0),(9,30,0),(2,6,0),(19,19,0),(5,7,0)]),
    (883,2,[(1,17,28),(1,0,0),(1,1,0),(35,38,0),(8,88,0),(11,91,0),(13,24,0)]),
    (887,5,[(1,21,39),(1,0,0),(15,29,0),(1,23,0),(36,50,0),(40,40,0),(16,37,0)]),
    (907,2,[(6,17,29),(1,0,0),(1,1,0),(50,58,0),(21,25,0),(10,16,0),(48,60,0)]),
    (911,17,[(3,12,28),(1,0,0),(60,85,0),(29,42,0),(24,37,0),(27,54,0),(3,71,0)]),
    (919,7,[(2,29,39),(1,0,0),(19,30,0),(10,20,0),(64,73,0),(21,22,0),(11,59,0)]),
    (929,3,[(1,4,27),(1,0,0),(18,51,0),(11,26,0),(24,79,0),(16,18,0),(20,40,0)]),
    (937,5,[(3,26,37),(1,0,0),(8,10,0),(10,14,0),(2,18,0),(11,26,0),(10,22,0)]),
    (941,2,[(3,14,21),(1,0,0),(1,1,0),(7,57,0),(38,40,0),(23,48,0),(44,85,0)])]
  apply ordinary_field_chunk rows [877,881,883,887,907,911,919,929,937,941] 877 70 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [947, 1019). -/
private theorem ordinary_field_block_15 {p : ℕ} (hp : p.Prime)
    (fit : 947≤p ∧ p<1019) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (947,2,[(1,5,5),(1,0,0),(1,1,0),(26,35,0),(10,42,0),(3,48,0),(2,10,0)]),
    (953,3,[(1,9,20),(1,0,0),(8,11,0),(26,28,0),(12,24,0),(7,16,0),(4,6,0)]),
    (967,5,[(2,10,37),(1,0,0),(18,20,0),(32,32,0),(15,23,0),(29,45,0),(37,59,0)]),
    (971,6,[(2,13,13),(1,0,0),(21,29,0),(4,15,0),(28,34,0),(11,45,0),(6,19,0)]),
    (977,3,[(2,2,23),(1,0,0),(1,33,0),(62,63,0),(24,50,0),(10,10,0),(30,42,0)]),
    (983,5,[(5,24,29),(1,0,0),(1,17,0),(3,13,0),(18,22,0),(9,17,0),(5,13,0)]),
    (991,6,[(1,3,32),(1,0,0),(46,65,0),(14,50,0),(31,84,0),(7,22,0),(5,6,0)]),
    (997,7,[(2,7,8),(1,0,0),(25,39,0),(9,10,0),(5,5,0),(27,29,0),(4,37,0)]),
    (1009,11,[(1,6,11),(1,0,0),(69,92,0),(17,74,0),(30,46,0),(13,13,0),(6,14,0)]),
    (1013,3,[(1,13,19),(1,0,0),(42,43,0),(37,0,0),(41,84,0),(18,40,0),(30,30,0)])]
  apply ordinary_field_chunk rows [947,953,967,971,977,983,991,997,1009,1013] 947 72 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [1019, 1087). -/
private theorem ordinary_field_block_16 {p : ℕ} (hp : p.Prime)
    (fit : 1019≤p ∧ p<1087) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (1019,2,[(2,9,29),(1,0,0),(1,1,0),(42,65,0),(38,42,0),(22,48,0),(30,60,0)]),
    (1021,10,[(1,7,34),(1,0,0),(14,15,0),(11,26,0),(7,28,0),(43,53,0),(3,7,0)]),
    (1031,14,[(3,28,37),(1,0,0),(6,16,0),(28,31,0),(33,37,0),(10,26,0),(55,74,0)]),
    (1033,5,[(1,0,14),(1,0,0),(14,33,0),(8,16,0),(17,38,0),(34,44,0),(2,19,0)]),
    (1039,3,[(3,7,15),(1,0,0),(10,17,0),(57,77,0),(11,19,0),(17,17,0),(1,7,0)]),
    (1049,3,[(2,9,36),(1,0,0),(32,71,0),(3,19,0),(26,62,0),(23,40,0),(45,79,0)]),
    (1051,7,[(2,19,19),(1,0,0),(20,45,0),(10,26,0),(7,20,0),(6,15,0),(7,38,0)]),
    (1061,2,[(1,30,35),(1,0,0),(1,1,0),(15,32,0),(16,52,0),(4,66,0),(36,72,0)]),
    (1063,3,[(2,4,21),(1,0,0),(53,56,0),(26,48,0),(61,78,0),(2,12,0),(3,38,0)]),
    (1069,6,[(1,0,34),(1,0,0),(59,66,0),(27,58,0),(12,66,0),(11,34,0),(21,46,0)])]
  apply ordinary_field_chunk rows [1019,1021,1031,1033,1039,1049,1051,1061,1063,1069] 1019 68 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [1087, 1153). -/
private theorem ordinary_field_block_17 {p : ℕ} (hp : p.Prime)
    (fit : 1087≤p ∧ p<1153) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (1087,3,[(2,5,29),(1,0,0),(12,33,0),(1,33,0),(2,32,0),(28,31,0),(33,34,0)]),
    (1091,2,[(1,14,14),(1,0,0),(1,1,0),(13,19,0),(9,45,0),(46,66,0),(2,28,0)]),
    (1093,5,[(1,5,39),(1,0,0),(28,55,0),(6,67,0),(9,19,0),(4,11,0),(97,118,0)]),
    (1097,3,[(1,27,32),(1,0,0),(2,19,0),(13,0,0),(35,48,0),(3,46,0),(17,31,0)]),
    (1103,5,[(1,6,26),(1,0,0),(41,43,0),(13,15,0),(6,9,0),(39,44,0),(11,42,0)]),
    (1109,2,[(1,17,31),(1,0,0),(1,1,0),(17,25,0),(38,70,0),(22,43,0),(39,49,0)]),
    (1117,2,[(1,0,11),(1,0,0),(1,1,0),(1,30,0),(14,25,0),(9,31,0),(24,34,0)]),
    (1123,2,[(4,6,23),(1,0,0),(1,1,0),(20,28,0),(11,43,0),(32,55,0),(6,29,0)]),
    (1129,11,[(1,4,40),(1,0,0),(43,44,0),(18,50,0),(52,60,0),(8,68,0),(53,65,0)]),
    (1151,17,[(1,4,21),(1,0,0),(9,30,0),(54,76,0),(31,78,0),(22,0,0),(13,48,0)])]
  apply ordinary_field_chunk rows [1087,1091,1093,1097,1103,1109,1117,1123,1129,1151] 1087 66 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [1153, 1229). -/
private theorem ordinary_field_block_18 {p : ℕ} (hp : p.Prime)
    (fit : 1153≤p ∧ p<1229) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (1153,5,[(2,6,11),(1,0,0),(3,20,0),(10,35,0),(22,37,0),(4,42,0),(88,93,0)]),
    (1163,5,[(3,21,32),(1,0,0),(18,26,0),(10,19,0),(73,98,0),(12,40,0),(6,33,0)]),
    (1171,2,[(1,20,37),(1,0,0),(1,1,0),(11,20,0),(15,45,0),(4,63,0),(13,40,0)]),
    (1181,7,[(3,29,33),(1,0,0),(12,33,0),(9,55,0),(25,25,0),(60,64,0),(1,5,0)]),
    (1187,2,[(2,17,36),(1,0,0),(1,1,0),(13,24,0),(26,37,0),(36,46,0),(17,40,0)]),
    (1193,3,[(1,14,29),(1,0,0),(12,23,0),(9,34,0),(2,31,0),(63,67,0),(21,59,0)]),
    (1201,11,[(3,20,26),(1,0,0),(9,35,0),(16,54,0),(27,46,0),(44,62,0),(20,30,0)]),
    (1213,2,[(5,7,23),(1,0,0),(1,1,0),(3,10,0),(13,37,0),(8,41,0),(21,32,0)]),
    (1217,3,[(1,12,22),(1,0,0),(29,44,0),(23,0,0),(43,50,0),(15,46,0),(4,26,0)]),
    (1223,5,[(1,8,21),(1,0,0),(10,65,0),(8,15,0),(41,48,0),(35,53,0),(7,45,0)])]
  apply ordinary_field_chunk rows [1153,1163,1171,1181,1187,1193,1201,1213,1217,1223] 1153 76 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [1229, 1297). -/
private theorem ordinary_field_block_19 {p : ℕ} (hp : p.Prime)
    (fit : 1229≤p ∧ p<1297) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (1229,2,[(1,21,37),(1,0,0),(1,1,0),(5,21,0),(48,58,0),(8,18,0),(7,8,0)]),
    (1231,3,[(1,6,17),(1,0,0),(33,52,0),(35,41,0),(46,62,0),(8,75,0),(24,27,0)]),
    (1237,2,[(3,23,25),(1,0,0),(1,1,0),(61,63,0),(11,40,0),(25,67,0),(8,59,0)]),
    (1249,7,[(1,0,34),(1,0,0),(34,50,0),(32,96,0),(21,86,0),(11,13,0),(29,39,0)]),
    (1259,2,[(1,25,33),(1,0,0),(1,1,0),(10,45,0),(14,57,0),(3,69,0),(3,7,0)]),
    (1277,2,[(3,5,21),(1,0,0),(1,1,0),(3,29,0),(14,23,0),(5,17,0),(15,21,0)]),
    (1279,3,[(1,11,35),(1,0,0),(27,80,0),(11,13,0),(8,34,0),(4,10,0),(3,55,0)]),
    (1283,2,[(2,3,17),(1,0,0),(1,1,0),(34,44,0),(10,57,0),(14,32,0),(62,67,0)]),
    (1289,6,[(1,15,37),(1,0,0),(18,39,0),(12,64,0),(32,42,0),(6,17,0),(29,46,0)]),
    (1291,2,[(4,16,35),(1,0,0),(1,1,0),(75,90,0),(24,50,0),(31,57,0),(44,58,0)])]
  apply ordinary_field_chunk rows [1229,1231,1237,1249,1259,1277,1279,1283,1289,1291] 1229 68 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Certificate for the ordinary primes in [1297, 1298). -/
private theorem ordinary_field_block_20 {p : ℕ} (hp : p.Prime)
    (fit : 1297≤p ∧ p<1298) (passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p) (n : ZMod p) :
  (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
  (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  let rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
    (1297,10,[(1,0,36),(1,0,0),(55,60,0),(7,55,0),(26,50,0),(42,59,0),(3,21,0)])]
  apply ordinary_field_chunk rows [1297] 1297 1 hp (by omega) fit passed n rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- One table certifies all ternary targets and, away from the five additional binary
exceptions, all nonzero binary targets. At a binary-regular row the last summand
of each nonzero-coset witness is zero. -/
private theorem ordinary_field_rows {p : ℕ} (hp : p.Prime) (lo : 5≤p) (hi : p≤1297)
    (h7 : p≠7) (ordinary : p∉([13,19,31,67,79,139,223]:List ℕ)) (n : ZMod p) :
    (∃ x y z : ZMod p, x≠0 ∧ x^6+y^6+z^6=n) ∧
    (p∉([37,43,61,73,109]:List ℕ) → n≠0 → ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n) := by
  have prime_pass : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) := by
    apply List.all_eq_true.mpr
    intro d hd
    have two : 2≤d := List.all_eq_true.mp (show ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => decide (2≤d)) by decide) d hd |> of_decide_eq_true
    by_cases v : d∣p
    · have ed := (hp.eq_one_or_self_of_dvd d v).resolve_left (by omega)
      simp [ed]
    · simp [show p%d≠0 from fun e => v (Nat.dvd_of_mod_eq_zero e)]
  have passed : ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun d => p==d || p%d != 0) && decide (5≤p) && decide (p≠7) && !([13,19,31,67,79,139,223]:List ℕ).contains p := by
    simp [prime_pass,lo,h7,ordinary]
  by_cases split10 : p < 607
  · by_cases split5 : p < 283
    · by_cases split2 : p < 109
      · by_cases split1 : p < 59
        · exact ordinary_field_block_0 hp (by omega) passed n
        · exact ordinary_field_block_1 hp (by omega) passed n
      · by_cases split3 : p < 173
        · exact ordinary_field_block_2 hp (by omega) passed n
        · by_cases split4 : p < 233
          · exact ordinary_field_block_3 hp (by omega) passed n
          · exact ordinary_field_block_4 hp (by omega) passed n
    · by_cases split7 : p < 419
      · by_cases split6 : p < 353
        · exact ordinary_field_block_5 hp (by omega) passed n
        · exact ordinary_field_block_6 hp (by omega) passed n
      · by_cases split8 : p < 467
        · exact ordinary_field_block_7 hp (by omega) passed n
        · by_cases split9 : p < 547
          · exact ordinary_field_block_8 hp (by omega) passed n
          · exact ordinary_field_block_9 hp (by omega) passed n
  · by_cases split15 : p < 947
    · by_cases split12 : p < 739
      · by_cases split11 : p < 661
        · exact ordinary_field_block_10 hp (by omega) passed n
        · exact ordinary_field_block_11 hp (by omega) passed n
      · by_cases split13 : p < 811
        · exact ordinary_field_block_12 hp (by omega) passed n
        · by_cases split14 : p < 877
          · exact ordinary_field_block_13 hp (by omega) passed n
          · exact ordinary_field_block_14 hp (by omega) passed n
    · by_cases split18 : p < 1153
      · by_cases split16 : p < 1019
        · exact ordinary_field_block_15 hp (by omega) passed n
        · by_cases split17 : p < 1087
          · exact ordinary_field_block_16 hp (by omega) passed n
          · exact ordinary_field_block_17 hp (by omega) passed n
      · by_cases split19 : p < 1229
        · exact ordinary_field_block_18 hp (by omega) passed n
        · by_cases split20 : p < 1297
          · exact ordinary_field_block_19 hp (by omega) passed n
          · exact ordinary_field_block_20 hp (by omega) passed n

/-- Every nonzero residue has a binary representation at every finite table prime
outside the thirteen exceptional rows. -/
theorem binary_small_nonzero {p : ℕ} (hp : p.Prime) (lo : 5≤p) (hi : p≤1297)
    (ordinary : p∉([7,13,19,31,37,43,61,67,73,79,109,139,223]:List ℕ))
    {n : ZMod p} (hn : n≠0) : ∃ x y : ZMod p, x≠0 ∧ x^6+y^6=n := by
  have h7 : p≠7 := fun eq => ordinary (by subst p; decide)
  have base : p∉([13,19,31,67,79,139,223]:List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary ⊢
    tauto
  apply (ordinary_field_rows hp lo hi h7 base n).2 _ hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary ⊢
  tauto

private theorem ordinary_three {p u : ℕ} (hp : p.Prime) (lo : 5≤p) (hi : p≤1297)
    (h7 : p≠7) (ordinary : p∉([13,19,31,67,79,139,223]:List ℕ)) :
    ∃ x : ℕ, 0<x ∧ x<p ∧ ∃ xs : List ℕ, xs.length=2 ∧ (∀ y∈xs, y<p) ∧
      x^6+(xs.map (·^6)).sum ≡ u [MOD p] := by
  obtain ⟨x,y,z,nz,sum⟩ := (ordinary_field_rows hp lo hi h7 ordinary (u:ZMod p)).1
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

/-- A fixed modulus only requires the prime-power precisions dividing it. -/
theorem modulus_iff_its_prime_powers {M r n : ℕ} (positive : 0<M) :
    (∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) ↔
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, p^k∣M → ∃ xs : List ℕ, xs.length=r ∧
      (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  constructor
  · rintro ⟨xs,len,_,_,eq⟩ p _ k dvd
    exact ⟨xs,len,eq.of_dvd dvd⟩
  · intro every
    let W (m : ℕ) : Prop := ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD m]
    have all (m : ℕ) : m∣M → 0 < m → W m := by
      induction m using Nat.recOnPrimePow with
      | zero => omega
      | one =>
        intro _ _
        exact ⟨List.replicate r 0,by simp,show _ % 1 = n % 1 by simp only [Nat.mod_one]⟩
      | prime_pow_mul a p k hp hpa _ ih =>
        intro dv positive
        have cop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
        have hs := (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_mul (r:=r) (k:=1) (n:=n) cop)
        simp only [pow_one] at hs
        exact hs.mpr ⟨every p hp k ((dvd_mul_right ..).trans dv),ih ((dvd_mul_left ..).trans dv) (Nat.pos_of_mul_pos_left positive)⟩
    have lift := (OMA.R_oeis_a350430_R1_H2_R1.Local.distinct_positive_iff (r:=r) (k:=1) (n:=n) positive)
    simp only [pow_one] at lift
    exact lift.mp (all M (dvd_refl M) positive)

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
    exact (modulus_iff_its_prime_powers positive).mpr (fun p hp k _ => every p hp k)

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
    (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) (hr : m≤r) (k : ℕ) :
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

private theorem enough_at_ordinary {p r n : ℕ} (hp : p.Prime) (hr : 6≤r)
    (sm : ¬(p=2 ∨ p=3 ∨ p=7)) (k : ℕ) :
    ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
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

/-- At every positive modulus nine or more summands suffice for every target.
Each representative may be chosen positive and distinct from the others. -/
theorem all_targets_of_nine_le {r : ℕ} (hr : 9≤r) (n : ℕ) :
    ∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M] := by
  apply all_moduli_iff_prime_powers.mpr
  intro p hp k
  by_cases sm : p=2 ∨ p=3 ∨ p=7
  · rcases sm with rfl|rfl|rfl
    · exact enough_at_small (m:=8) (Or.inl rfl) (by omega) k
    · exact enough_at_small (m:=9) (Or.inr (Or.inl rfl)) (by omega) k
    · exact enough_at_small (m:=7) (Or.inr (Or.inr rfl)) (by omega) k
  exact enough_at_ordinary hp (by omega) sm k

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

/-- From seven summands onward, the only restrictions occur at the small
primes whose unit-count modulus exceeds the number of summands. -/
theorem all_moduli_seven_le {r n : ℕ} (hr : 7≤r) :
    (∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
      (∀ x∈xs, 0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔
    (∀ p m : ℕ, (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7) → r < m →
      n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%m ∧ u%m≤r) := by
  rw [all_moduli_iff_prime_powers]
  have small {p m : ℕ} (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7)) :
      p.Prime := by rcases rule with eq|eq|eq <;> cases eq <;> decide
  constructor
  · intro h p m rule bound
    exact (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt rule bound).mp (h p (small rule))
  · intro h p hp k
    have get {q m : ℕ} (rule : (q,m)=(2,8) ∨ (q,m)=(3,9) ∨ (q,m)=(7,7)) :
        ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD q^k] := by
      by_cases stop : r < m
      · exact (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt rule stop).mpr
          (h q m rule stop) k
      · exact enough_at_small rule (by omega) k
    by_cases sm : p=2 ∨ p=3 ∨ p=7
    · rcases sm with rfl|rfl|rfl
      · exact get (m:=8) (Or.inl rfl)
      · exact get (m:=9) (Or.inr (Or.inl rfl))
      · exact get (m:=7) (Or.inr (Or.inr rfl))
    · exact enough_at_ordinary hp (by omega) sm k

/-- A single congruence modulo the square of the target detects exact natural
powers. At each prime divisor it determines the exponent in the target. -/
theorem power_mod_target_square_iff {n k : ℕ} :
    (∃ x : ℕ, x^k ≡ n [MOD n^2]) ↔ ∃ x : ℕ, x^k=n := by
  constructor
  · rintro ⟨x,eq⟩
    by_cases z : n=0
    · subst n; exact ⟨x,by simpa [Nat.ModEq] using eq⟩
    have factor (p : ℕ) (mem : p∈n.primeFactors) : k ∣ n.factorization p := by
      have hp := Nat.prime_of_mem_primeFactors mem
      let e := n.factorization p
      have ep : 1≤e := (hp.pow_dvd_iff_le_factorization z).mp (by simpa using Nat.dvd_of_mem_primeFactors mem)
      have pos : n^2≠0 := pow_ne_zero _ z
      have big : p^(e+1) ∣ n^2 := by
        apply (hp.pow_dvd_iff_le_factorization pos).mpr
        simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
        change e+1≤2*e; omega
      have last : ¬p^(e+1) ∣ n := by rw [hp.pow_dvd_iff_le_factorization z]; omega
      have next : ¬p^(e+1) ∣ x^k := fun h => last ((eq.dvd_iff big).mp h)
      have xn : x^k≠0 := fun h => next (h ▸ dvd_zero _)
      have good : p^e ∣ x^k := (eq.dvd_iff ((pow_dvd_pow p (by omega : e≤e+1)).trans big)).mpr
        ((hp.pow_dvd_iff_le_factorization z).mpr le_rfl)
      rw [hp.pow_dvd_iff_le_factorization xn] at next good
      have same : (x^k).factorization p=e := by omega
      rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at same
      exact ⟨_,same.symm⟩
    refine ⟨∏ p∈n.primeFactors, p^(n.factorization p/k),?_⟩
    rw [←Finset.prod_pow]
    calc
      _ = ∏ p∈n.primeFactors,p^(n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [←pow_mul,Nat.div_mul_cancel (factor p hp)]
      _ = n := (Nat.prod_primeFactors_pow_factorization z).symm
  · rintro ⟨x,rfl⟩; exact ⟨x,Nat.ModEq.refl _⟩

/-- Solubility with one positive sixth-power base modulo every positive
modulus is equivalent to being an actual sixth power (including zero). -/
theorem one_sixth_power_iff {n : ℕ} :
    (∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=1 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔ ∃ x : ℕ,x^6=n := by
  constructor
  · intro all
    by_cases z : n=0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨xs,sz,_,_,eq⟩ := all (n^2) (pow_pos (Nat.pos_of_ne_zero z) _)
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp sz
    exact power_mod_target_square_iff.mp ⟨x,by simpa using eq⟩
  · rintro ⟨x,rfl⟩
    apply all_moduli_iff_prime_powers.mpr
    exact fun _ _ _ => ⟨[x],rfl,by simp [Nat.ModEq]⟩

private theorem inert_coordinate_dvd {p x y : ℕ} (hp : p.Prime) (inert : p%4=3)
    (hit : p∣x^6+y^6) : p∣x := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra miss
  have xx : (x:ZMod p)≠0 := fun z => miss ((ZMod.natCast_eq_zero_iff ..).mp z)
  have sum : (x:ZMod p)^6+(y:ZMod p)^6=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff ..).mpr hit
  have square : IsSquare (-1:ZMod p) := by
    refine ⟨((y:ZMod p)/(x:ZMod p))^3,?_⟩
    field_simp [xx]
    linear_combination -sum
  exact (show ¬IsSquare (-1:ZMod p) by simp [FiniteField.isSquare_neg_one_iff,inert]) square

/-- A binary target soluble at every modulus has exponent divisible by six
at every prime congruent to three modulo four. -/
theorem two_sixths_inert_exponent {n p : ℕ} (hp : p.Prime) (inert : p%4=3)
    (all : ∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) : 6 ∣ n.factorization p := by
  by_cases zero : n=0
  · simp [zero]
  have powers := all_moduli_iff_prime_powers.mp all p hp
  have shape : ∃ j u : ℕ, n=p^(6*j)*u ∧ ¬p∣u := by
    by_cases three : p=3
    · subst p
      obtain ⟨j,u,eq,lo,hi⟩ := ((OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff
        (m:=9) (Or.inr (Or.inl rfl)) (by decide : 2≤6)).mp powers).resolve_left zero
      exact ⟨j,u,eq,by omega⟩
    have two : p≠2 := by omega
    have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.dvd_mul.mp (show p∣2*3 from h) with d|d
      · exact two ((Nat.prime_two.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one)
      · exact three ((Nat.prime_three.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one))
    obtain ⟨j,u,eq,x,hx,ys,len,primitive⟩ := ((all_powers_iff_primitive hp cop).mp powers).resolve_left zero
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show ys.length=1 by omega)
    refine ⟨j,u,eq,?_⟩
    intro dv
    have hit : p∣x^6+y^6 := (show x^6+y^6 ≡ u [MOD p] by simpa using primitive).dvd_iff (dvd_refl _) |>.mpr dv
    exact hx (inert_coordinate_dvd hp inert hit)
  obtain ⟨j,u,eq,unit⟩ := shape
  have un : u≠0 := by rintro rfl; simp at unit
  rw [eq,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) un,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd unit,add_zero,Nat.factorization_pow_self hp]
  exact dvd_mul_right _ _

open Filter Finset Topology
open scoped Function Classical

/-- A finite family of periodic tests with pairwise coprime periods has density
equal to the product of the individual finite residue fractions. -/
theorem coprime_periodic_density {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (pos : ∀ i, 0<q i) (cop : Pairwise (Nat.Coprime on q)) (A : ι → Finset ℕ)
    (inside : ∀ i a, a∈A i → a<q i) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀i,n%(q i)∈A i)).card:ℝ)/N)
      atTop (𝓝 (∏ i, ((A i).card:ℝ)/(q i))) := by
  classical
  let M := ∏ i, q i
  have mp : 0<M := prod_pos (fun i _ => pos i)
  let B := (range M).filter fun n => ∀i,n%(q i)∈A i
  have period (n : ℕ) : n%M∈B ↔ ∀i,n%(q i)∈A i := by
    have eq (i : ι) : n%M%(q i)=n%(q i) := Nat.mod_mod_of_dvd n (dvd_prod_of_mem q (mem_univ i))
    simp only [B,mem_filter,mem_range,Nat.mod_lt _ mp,true_and,eq]
  have size : B.card=∏i,(A i).card := by
    rw [←Fintype.card_piFinset]
    apply card_bij (fun n _ i => n%(q i))
    · intro n hn
      exact Fintype.mem_piFinset.mpr (mem_filter.mp hn).2
    · intro a ha b hb eq
      let crt := ZMod.prodEquivPi q cop
      have congr : (a : ZMod M)=(b : ZMod M) := by
        apply crt.injective
        funext i
        simpa only [crt,ZMod.prodEquivPi_apply,map_natCast] using
          (ZMod.natCast_eq_natCast_iff a b (q i)).mpr (congrFun eq i)
      exact ((ZMod.natCast_eq_natCast_iff a b M).mp congr).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
    · intro v hv
      have nn (i : ι) (_ : i∈(univ : Finset ι)) := (pos i).ne'
      have pw : Set.Pairwise (↑(univ : Finset ι)) (Nat.Coprime on q) :=
        fun _ _ _ _ ne => cop ne
      let x := Nat.chineseRemainderOfFinset v q univ nn pw
      have eq : ∀i, x.val%(q i)=v i := fun i =>
        Eq.trans (x.property i (mem_univ i)) (Nat.mod_eq_of_lt (inside _ _ (Fintype.mem_piFinset.mp hv i)))
      exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod ..),
        fun i => eq i ▸ Fintype.mem_piFinset.mp hv i⟩,funext eq⟩
  have h := OMA.R_oeis_a350430_R1_H2_R1.Local.classes_frequency mp B
    (fun a ha => mem_range.mp (mem_filter.mp ha).1)
  change Tendsto (fun N : ℕ => (((range N).filter (fun n => n%M∈B)).card:ℝ)/N) _ _ at h
  simpa only [period,size,M,Nat.cast_prod,prod_div_distrib] using h

/-- Passing to any fixed finite intersection preserves the product formula for
local tests approximable at increasing coprime periods. At each period only the
zero class may disagree with the limiting predicate. -/
theorem coprime_limit_density {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop)
    (q : ι → ℕ → ℕ) (A : ι → ℕ → Finset ℕ) (δ : ι → ℝ)
    (pos : ∀ i j, 0<q i j) (cop : ∀ j, Pairwise (fun i k => (q i j).Coprime (q k j)))
    (inside : ∀ i j a, a∈A i j → a<q i j)
    (away : ∀ i j n, ¬q i j ∣ n → (n%(q i j) ∈ A i j ↔ P i n))
    (mass : ∀ i, Tendsto (fun j => ((A i j).card:ℝ)/(q i j)) atTop (𝓝 (δ i)))
    (thin : ∀ i, Tendsto (fun j => (1:ℝ)/(q i j)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀i,P i n)).card:ℝ)/N)
      atTop (𝓝 (∏ i, δ i)) := by
  classical
  let L (i : ι) (j : ℕ) := (A i j).erase 0
  let U (i : ι) (j : ℕ) := insert 0 (A i j)
  have loMass (i : ι) : Tendsto (fun j => ((L i j).card:ℝ)/(q i j)) atTop (𝓝 (δ i)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (mass i).sub (thin i)) (mass i)
    · apply Eventually.of_forall; intro j
      rw [←sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      by_cases x : 0∈A i j
      · have e := card_erase_add_one x
        have e' : ((L i j).card:ℝ)+1=(A i j).card := by exact_mod_cast e
        linarith
      · simp [L,erase_eq_of_notMem x]
    · exact Eventually.of_forall (fun j => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (erase_subset ..))) (by positivity))
  have upMass (i : ι) : Tendsto (fun j => ((U i j).card:ℝ)/(q i j)) atTop (𝓝 (δ i)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (mass i)
      (by simpa only [add_zero] using (mass i).add (thin i))
    · exact Eventually.of_forall (fun j => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (subset_insert ..))) (by positivity))
    · apply Eventually.of_forall; intro j
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_insert_le 0 (A i j)
  have loLimit := tendsto_finsetProd (univ : Finset ι) (fun i _ => loMass i)
  have upLimit := tendsto_finsetProd (univ : Finset ι) (fun i _ => upMass i)
  apply Metric.tendsto_nhds.mpr
  intro ε posε
  have gap := half_pos posε
  obtain ⟨j,lo,up⟩ :=
    ((Metric.tendsto_nhds.mp loLimit _ gap).and (Metric.tendsto_nhds.mp upLimit _ gap)).exists
  have lower := coprime_periodic_density (fun i => q i j) (fun i => pos i j) (cop j)
    (fun i => L i j) (fun i a h => inside i j a (mem_erase.mp h).2)
  have upper := coprime_periodic_density (fun i => q i j) (fun i => pos i j) (cop j)
    (fun i => U i j) (fun i a h => by rcases mem_insert.mp h with rfl|h; exact pos i j; exact inside i j a h)
  filter_upwards [Metric.tendsto_nhds.mp lower _ gap,Metric.tendsto_nhds.mp upper _ gap] with N hL hU
  have lowerCount : (((range N).filter (fun n => ∀i,n%(q i j)∈L i j)).card:ℝ)/N ≤
      (((range N).filter (fun n => ∀i,P i n)).card:ℝ)/N := by
    apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro n hn
    obtain ⟨hN,all⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hN,fun i => ?_⟩
    obtain ⟨nz,mem⟩ := mem_erase.mp (all i)
    exact (away i j n (fun d => nz (Nat.mod_eq_zero_of_dvd d))).mp mem
  have upperCount : (((range N).filter (fun n => ∀i,P i n)).card:ℝ)/N ≤
      (((range N).filter (fun n => ∀i,n%(q i j)∈U i j)).card:ℝ)/N := by
    apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro n hn
    obtain ⟨hN,all⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hN,fun i => ?_⟩
    by_cases d : q i j ∣ n
    · exact mem_insert.mpr (Or.inl (Nat.mod_eq_zero_of_dvd d))
    · exact mem_insert.mpr (Or.inr ((away i j n d).mpr (all i)))
  simp only [Real.dist_eq,abs_lt] at lo up hL hU ⊢
  constructor <;> linarith only [lo.1,up.2,hL.1,hU.2,lowerCount,upperCount]

/-- Independent local prime-power tests have the product of their local
densities when their only undetermined class at precision 6j is zero. -/
theorem finite_prime_density_product (S : Finset ℕ) (P : ℕ → ℕ → Prop)
    (A : ℕ → ℕ → Finset ℕ) (δ : ℕ → ℝ) (prime : ∀p∈S,p.Prime)
    (inside : ∀p∈S, ∀j a, a∈A p j → a<p^(6*j))
    (away : ∀p∈S, ∀j n, ¬p^(6*j)∣n → (n%(p^(6*j))∈A p j ↔ P p n))
    (mass : ∀p∈S, Tendsto (fun j : ℕ => ((A p j).card:ℝ)/(p^(6*j):ℕ)) atTop (𝓝 (δ p))) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀p∈S,P p n)).card:ℝ)/N)
      atTop (𝓝 (∏p∈S,δ p)) := by
  classical
  have h := coprime_limit_density (ι:=S) (fun i n => P i.val n) (fun i j => i.val^(6*j))
    (fun i j => A i.val j) (fun i => δ i.val) (fun i j => pow_pos (prime _ i.property).pos _)
    (fun j i k ne => Nat.coprime_pow_primes _ _ (prime _ i.property) (prime _ k.property)
      (fun eq => ne (Subtype.ext eq)))
    (fun i => inside _ i.property) (fun i => away _ i.property) (fun i => mass _ i.property) ?_
  · simpa only [Subtype.forall,prod_coe_sort] using h
  · intro i
    have hp : (1:ℝ) < i.val := by exact_mod_cast (prime _ i.property).one_lt
    have b : (1:ℝ)<(i.val:ℝ)^6 := one_lt_pow₀ hp (by decide)
    have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(i.val:ℝ)^6)
      (show 1/(i.val:ℝ)^6<1 by rw [div_lt_iff₀ (by positivity : (0:ℝ)<(i.val:ℝ)^6)]; simpa)
    simpa only [Nat.cast_pow,div_pow,one_pow,←pow_mul] using z

private theorem digit_density_approx {B m : ℕ} (hB : 1 < B) (hm : 0 < m) (div : m∣B)
    (D : Finset ℕ) (inside : ∀ a∈D, a < m) :
    ∃ A : ℕ → Finset ℕ, (∀ J, ∀ a ∈ A J, a < B^J) ∧
    (∀ J n, ¬ B^J ∣ n → (n % (B^J) ∈ A J ↔ (n=0 ∨ ∃ j u : ℕ, n=B^j*u ∧ u%m∈D))) ∧
    Tendsto (fun J => ((A J).card:ℝ)/(B:ℝ)^J) atTop
      (𝓝 (if 0∈D then ((D.card:ℝ)*(B/m:ℕ))/(B:ℝ) else ((D.card:ℝ)*(B/m:ℕ))/((B:ℝ)-1))) := by
  classical
  let U (b : ℕ) := (Finset.range (B^(b+1))).filter (fun x => x%m∈D)
  let A : ℕ → Finset ℕ := Nat.rec ∅ fun b prev =>
    U b ∪ (if 0∈D then ∅ else prev.image (B*·))
  have recA (b : ℕ) : A (b+1) = U b ∪ (if 0∈D then ∅ else (A b).image (B*·)) := rfl
  have bp : 0 < B := by omega
  have block (b : ℕ) : m ∣ B^(b+1) := div.trans (dvd_pow_self B (by omega))
  have bounds (b : ℕ) : ∀ a∈A b, a < B^b := by
    induction b with
    | zero => simp [A]
    | succ b ih =>
      intro a ha
      rw [recA,Finset.mem_union] at ha
      rcases ha with ha|ha
      · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · split at ha
        · simp at ha
        · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_left (ih _ hx) bp
  have base (b n : ℕ) : n%(B^(b+1))∈U b ↔ n%m∈D := by
    simp [U,Nat.mod_lt _ (pow_pos bp _),Nat.mod_mod_of_dvd _ (block b)]
  refine ⟨A,bounds,?_,?_⟩
  · intro J
    induction J with
    | zero => simp
    | succ b ih =>
      intro n away
      have nz : n≠0 := fun eq => away (eq ▸ dvd_zero _)
      rw [recA,Finset.mem_union,base,or_iff_right nz]
      constructor
      · rintro (good|mem)
        · exact ⟨0,n,by simp,good⟩
        · split at mem
          · simp at mem
          · obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp mem
            have dvd : B∣n := by
              have modEq := (Nat.mod_modEq n (B^(b+1))).of_dvd (dvd_pow_self B (by omega))
              rw [←ex] at modEq
              exact (modEq.dvd_iff (dvd_refl B)).mp (dvd_mul_right _ _)
            obtain ⟨v,rfl⟩ := dvd
            rw [pow_succ',Nat.mul_mod_mul_left] at ex
            have eq := Nat.eq_of_mul_eq_mul_left bp ex
            have safe : ¬B^b∣v := fun h => away (pow_succ' B b ▸ Nat.mul_dvd_mul_left B h)
            have hn := (ih v safe).mp (eq ▸ hx)
            rcases hn with z|⟨j,u,eq',hu⟩
            · simp [z] at nz
            · exact ⟨j+1,u,by rw [eq',pow_succ',mul_assoc],hu⟩
      · rintro ⟨j,u,eq,hu⟩
        cases j with
        | zero => simp only [pow_zero,one_mul] at eq; exact Or.inl (eq ▸ hu)
        | succ j =>
          have d : B∣n := ⟨B^j*u,by rw [eq,pow_succ',mul_assoc]⟩
          by_cases z : 0∈D
          · left; rwa [Nat.mod_eq_zero_of_dvd (div.trans d)]
          · right
            rw [if_neg z,eq,pow_succ' B b,pow_succ' B j,mul_assoc,Nat.mul_mod_mul_left]
            apply Finset.mem_image.mpr
            refine ⟨_,(ih (B^j*u) ?_).mpr (Or.inr ⟨j,u,rfl,hu⟩),rfl⟩
            intro dv
            apply away
            rw [eq,pow_succ' B b,pow_succ' B j,mul_assoc]
            exact Nat.mul_dvd_mul_left B dv
  · have cnt (b : ℕ) : (U b).card = D.card*(B/m)*B^b := by
      let N := B^(b+1)
      have hN : N=m*((B/m)*B^b) := by
        dsimp [N]; rw [pow_succ',←mul_assoc,Nat.mul_div_cancel' div]
      have one (a : ℕ) (ha : a∈D) : ((Finset.range N).filter (fun x => x%m=a)).card = (B/m)*B^b := by
        have eq : ((Finset.range N).filter (fun x => x%m=a)).card=N.count (· ≡ a [MOD m]) := by
          rw [Nat.count_eq_card_filter_range]
          simp only [Nat.ModEq,Nat.mod_eq_of_lt (inside a ha)]
        rw [eq,Nat.count_modEq_card N hm a,hN]
        simp [Nat.mul_div_cancel_left _ hm]
      change ((Finset.range N).filter (fun x => x%m ∈ D)).card = _
      rw [←Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) D (·%m)]
      calc
        _ = ∑ _a∈D, (B/m)*B^b := Finset.sum_congr rfl one
        _ = _ := by simp [mul_assoc]
    have breal : (1:ℝ)<(B:ℝ) := by exact_mod_cast hB
    have b0 : (B:ℝ)≠0 := by linarith
    let k : ℝ := (D.card:ℝ)*(B/m:ℕ)
    by_cases z : 0∈D
    · rw [if_pos z]
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop 1] with b hb
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
      rw [recA,if_pos z,Finset.union_empty,cnt,pow_succ]
      push_cast
      field_simp
    · rw [if_neg z]
      have disj (b : ℕ) : Disjoint (U b) ((A b).image (B*·)) := by
        apply Finset.disjoint_left.mpr
        rintro n hn ht
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ht
        have mem := (Finset.mem_filter.mp hn).2
        rw [Nat.mod_eq_zero_of_dvd (div.trans (dvd_mul_right B t))] at mem
        exact z mem
      have count (b : ℕ) : ((A (b+1)).card : ℝ)= k*(B:ℝ)^b+(A b).card := by
        rw [recA,if_neg z,Finset.card_union_of_disjoint (disj b),cnt,
          Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left bp eq)]
        push_cast; rfl
      have closed (b : ℕ) : ((B:ℝ)-1)*(A b).card = k*((B:ℝ)^b-1) := by
        induction b with
        | zero => simp [A]
        | succ b ih =>
          rw [count,pow_succ]
          linear_combination ih
      have diff : (B:ℝ)-1 ≠ 0 := by linarith
      have eq (b : ℕ) : ((A b).card:ℝ)/(B:ℝ)^b = k/((B:ℝ)-1)*(1-(1/(B:ℝ))^b) := by
        rw [div_pow,one_pow]
        field_simp [b0,diff]
        linear_combination closed b
      simp_rw [eq]
      have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ)≤1/(B:ℝ))
        (show 1/(B:ℝ)<1 by rw [div_lt_iff₀ (by positivity : (0:ℝ)<B)]; simpa)
      simpa [k] using ((tendsto_const_nhds (x:=k/((B:ℝ)-1))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub lim))

/-- For a finite set of primes, test a target after removing whole sixth
powers of each prime. The digit modulus may depend on the prime. -/
theorem digit_density_product (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (prime : ∀p∈S,p.Prime) (mpos : ∀p∈S,0 < m p) (divides : ∀p∈S,m p∣p^6)
    (insideD : ∀p∈S,∀a∈D p,a < m p) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀p∈S, n=0 ∨
      ∃ j u : ℕ, n=p^(6*j)*u ∧ u%(m p)∈D p)).card:ℝ)/N) atTop
      (𝓝 (∏p∈S, (((D p).card*(p^6/m p):ℕ):ℝ)/
        ((if 0∈D p then p^6 else p^6-1):ℕ))) := by
  classical
  let pred (p n : ℕ) := n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ u%(m p)∈D p
  let num (p : ℕ) := (D p).card*(p^6/m p)
  let den (p : ℕ) := if 0∈D p then p^6 else p^6-1
  let δ (p : ℕ) : ℝ := num p / den p
  have approximants (p : ℕ) (hp : p∈S) : ∃ A : ℕ → Finset ℕ,
      (∀j a, a∈A j → a<p^(6*j)) ∧
      (∀j n, ¬p^(6*j)∣n → (n%(p^(6*j)) ∈ A j ↔ pred p n)) ∧
      Tendsto (fun j : ℕ => ((A j).card:ℝ)/(p^(6*j):ℕ)) atTop (𝓝 (δ p)) := by
    have B : 1<p^6 := one_lt_pow₀ (prime p hp).one_lt (by decide)
    have inD := insideD p hp
    obtain ⟨A,bd,away,mass⟩ := digit_density_approx B (mpos p hp) (divides p hp) (D p) inD
    refine ⟨A,by simpa only [pow_mul] using bd,by simpa only [pred,pow_mul] using away,?_⟩
    have factor : (if 0∈D p then ((D p).card:ℝ)*(p^6/m p:ℕ)/(p^6:ℕ) else
        ((D p).card:ℝ)*(p^6/m p:ℕ)/((p^6:ℕ)-1:ℝ)) = δ p := by
      by_cases hz : 0∈D p <;> simp [δ,num,den,hz,Nat.cast_sub (show 1≤p^6 by omega)]
    rw [←factor]
    simpa only [Nat.cast_pow,pow_mul] using mass
  choose A inside away mass using approximants
  let sets (p j : ℕ) := if hp : p∈S then A p hp j else ∅
  have joint := finite_prime_density_product S pred sets δ prime
    (fun p hp => by simpa only [sets,dif_pos hp] using inside p hp)
    (fun p hp => by simpa only [sets,dif_pos hp] using away p hp)
    (fun p hp => by simpa only [sets,dif_pos hp] using mass p hp)
  simpa only [δ,num,den,pred] using joint

open Filter Finset Topology
open scoped Classical

/-- Exact natural densities of targets expressible as a sum of three, four, five
or six distinct positive sixth powers modulo every positive modulus. The summands
may depend on the modulus. -/
theorem all_moduli_natural_density {r : ℕ} (lo : 3≤r) (hi : r≤6) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀ M : ℕ, 0<M →
      ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M])).card:ℝ)/N) atTop (𝓝 (
      match r with
      | 3 => 3541545844149502791556339973113365665423073391/184872344444717896717280061747490905411637739520
      | 4 => 601212171/6946728776
      | 5 => 471625/2209168
      | _ => 9261/21242)) := by
  classical
  let small : Finset ℕ := {2,3,7}
  let other : List ℕ := [13,19,31,67,79,139,223]
  let S := small ∪ other.toFinset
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
  let m (p : ℕ) := if p=2 then 8 else if p=3 then 9 else p
  let D (p : ℕ) := if p∈small then Icc 1 r else range p \ (exceptions r p).toFinset
  let pred (p n : ℕ) := n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ u%(m p)∈D p
  let num (p : ℕ) := (D p).card*(p^6/m p)
  let den (p : ℕ) := if 0∈D p then p^6 else p^6-1
  let δ (p : ℕ) : ℝ := num p / den p
  have prime : ∀p∈S,p.Prime := by decide +kernel
  have mpos : ∀p∈S,0 < m p := by decide +kernel
  have divides : ∀p∈S,m p∣p^6 := by decide +kernel
  have largeMod : ∀p∈small,6 < m p := by decide +kernel
  have disj : Disjoint small other.toFinset := by decide +kernel
  have smallSpec {p t : ℕ} : ((p,t)=(2,8) ∨ (p,t)=(3,9) ∨ (p,t)=(7,7)) ↔ p∈small ∧ t=m p := by
    constructor
    · rintro (e|e|e) <;> cases e <;> decide
    · rintro ⟨hs,rfl⟩
      simp only [small,mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl <;> decide
  have outside {p : ℕ} (h : p∉small) : m p=p := by
    simp only [small,mem_insert,mem_singleton] at h
    simp [m,show p≠2 by omega,show p≠3 by omega]
  have nonsmall {p : ℕ} (hp : p∈other) : p∉small := fun hs =>
    Finset.disjoint_left.mp disj hs (List.mem_toFinset.mpr hp)
  have equiv (n : ℕ) :
      (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs,0<x) ∧
       (xs.map (·^6)).sum ≡ n [MOD M]) ↔ ∀p∈S,pred p n := by
    refine (all_moduli_finite_test (n:=n) lo hi).trans ?_
    change (n=0 ∨ ((∀p t, (p,t)=(2,8) ∨ (p,t)=(3,9) ∨ (p,t)=(7,7) →
        ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%t ∧ u%t≤r) ∧
        ∀ p∈other, ∃ j u : ℕ, n=p^(6*j)*u ∧ u%p∉exceptions r p)) ↔ _
    constructor
    · rintro (zero|⟨ss,os⟩) p hp
      · exact Or.inl zero
      right
      rcases mem_union.mp hp with sm|o
      · obtain ⟨j,u,eq,min,max⟩ := ss p (m p) (smallSpec.mpr ⟨sm,rfl⟩)
        exact ⟨j,u,eq,by simp [D,sm]; omega⟩
      · have oo := List.mem_toFinset.mp o
        have sm := nonsmall oo
        obtain ⟨j,u,eq,mem⟩ := os p oo
        refine ⟨j,u,eq,?_⟩
        simp [D,sm,outside sm,Nat.mod_lt _ (prime p hp).pos,mem]
    · intro all
      by_cases zero : n=0
      · exact Or.inl zero
      right
      constructor
      · intro p t h
        obtain ⟨sm,rfl⟩ := smallSpec.mp h
        obtain ⟨j,u,eq,mem⟩ := (all p (mem_union_left _ sm)).resolve_left zero
        have bounds : 1 ≤ u % m p ∧ u % m p ≤ r := by simpa [D,sm] using mem
        exact ⟨j,u,eq,by omega,bounds.2⟩
      · intro p oo
        have sm := nonsmall oo
        obtain ⟨j,u,eq,mem⟩ := (all p (mem_union_right _ (List.mem_toFinset.mpr oo))).resolve_left zero
        exact ⟨j,u,eq,by simpa [D,sm,outside sm,Nat.mod_lt _ (prime p (mem_union_right _ (List.mem_toFinset.mpr oo))).pos] using mem⟩
  have inD (p : ℕ) (_hp : p∈S) : ∀ a∈D p, a < m p := by
    intro a ha
    by_cases sm : p∈small
    · have h : a≤r := (mem_Icc.mp (show a∈Icc 1 r by simpa [D,sm] using ha)).2
      have := largeMod p sm
      omega
    · rw [outside sm]
      have h : a∈range p \ (exceptions r p).toFinset := by simpa [D,sm] using ha
      exact mem_range.mp (mem_sdiff.mp h).1
  have joint := digit_density_product S m D prime mpos divides inD
  change Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀p∈S,pred p n)).card:ℝ)/N) atTop (𝓝 (∏p∈S,δ p)) at joint
  simp_rw [equiv]
  let top (r : ℕ) : ℕ := match r with
    | 3 => 3541545844149502791556339973113365665423073391
    | 4 => 601212171
    | 5 => 471625
    | _ => 9261
  let bot (r : ℕ) : ℕ := match r with
    | 3 => 184872344444717896717280061747490905411637739520
    | 4 => 6946728776
    | 5 => 2209168
    | _ => 21242
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  have cross : (∏p∈S,num p)*bot r = (top r)*(∏p∈S,den p) := by
    rcases cases with e|e|e|e <;> subst r <;> decide +kernel
  have nz : 0 < ∏p∈S,den p := by
    apply prod_pos
    intro p hp
    have b : 1<p^6 := one_lt_pow₀ (prime p hp).one_lt (by decide)
    dsimp [den]
    split <;> omega
  have nb : 0 < bot r := by rcases cases with e|e|e|e <;> rw [e] <;> decide
  have eval : (∏p∈S,δ p) = (top r:ℝ)/(bot r) := by
    simp only [δ,prod_div_distrib,←Nat.cast_prod]
    apply (div_eq_div_iff (by exact_mod_cast nz.ne') (by exact_mod_cast nb.ne')).mpr
    exact_mod_cast cross
  rw [eval] at joint
  convert joint using 2
  rcases cases with e|e|e|e <;> subst r <;> norm_num [top,bot]

/-- Exact natural densities of targets soluble at every modulus with seven
or eight distinct positive sixth-power bases. -/
theorem seven_eight_natural_density {r : ℕ} (cases : r=7 ∨ r=8) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => ∀ M : ℕ, 0 < M →
      ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]).card:ℝ)/N)
      atTop (𝓝 (if r=7 then (9:ℝ)/13 else 81/91)) := by
  classical
  let S : Finset ℕ := if r=7 then {2,3} else {3}
  let m (p : ℕ) := if p=2 then 8 else 9
  let D (_p : ℕ) := Finset.Icc 1 r
  have prime : ∀ p∈S, p.Prime := by
    rcases cases with rfl|rfl <;> norm_num [S]
  have positive : ∀ p∈S, 0 < m p := by intro p _; dsimp [m]; split <;> decide
  have divides : ∀ p∈S, m p ∣ p^6 := by
    rcases cases with rfl|rfl <;> simp [S,m]
  have inside : ∀ p∈S, ∀ a∈D p, a < m p := by
    intro p hp a ha
    have top := (Finset.mem_Icc.mp ha).2
    rcases cases with rfl|rfl <;> simp [S] at hp <;> simp [m] <;> split <;> omega
  have limit := digit_density_product S m D prime positive divides inside
  have tests (n : ℕ) :
      (∀ M : ℕ, 0 < M → ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]) ↔
      ∀p∈S,n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ u%(m p)∈D p := by
    rw [all_moduli_seven_le (by omega)]
    have conv {p d : ℕ} (eq : m p=d) :
        (n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ 0<u%d ∧ u%d≤r) ↔
        (n=0 ∨ ∃ j u : ℕ, n=p^(6*j)*u ∧ u%(m p)∈D p) := by
      simp [eq,D,Nat.succ_le_iff]
    constructor
    · intro all p hp
      have choices : p=2 ∨ p=3 := by rcases cases with rfl|rfl <;> simp [S] at hp <;> omega
      rcases choices with rfl|rfl
      · apply (conv (d:=8) rfl).mp
        exact all 2 8 (Or.inl rfl) (by rcases cases with rfl|rfl <;> simp [S] at hp ⊢)
      · exact (conv (d:=9) rfl).mp (all 3 9 (Or.inr (Or.inl rfl)) (by omega))
    · intro all p d rule lt
      rcases rule with e|e|e <;> cases e
      · exact (conv (d:=8) rfl).mpr (all 2 (by rcases cases with rfl|rfl <;> simp [S] at lt ⊢))
      · exact (conv (d:=9) rfl).mpr (all 3 (by rcases cases with rfl|rfl <;> simp [S]))
      · omega
  simp_rw [tests]
  convert limit using 2
  rcases cases with rfl|rfl <;> norm_num [S,D,m,Finset.prod_insert]

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Finset
open scoped Classical

-- The Dirichlet-series argument is the earlier FixedBaseSolutionDensity proof
-- in upstream research PR #227450, also used in InertPrimeReciprocals.lean
-- at original commit fe29222547cbba6a7f714fd05d2dfc334c625b77.
/-- The reciprocals of primes in any reduced arithmetic progression have divergent sum. -/
private theorem two_sixths_prime_reciprocals {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1:ℝ)/n else 0) := by
  classical
  intro hs
  let g (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then 1/n else 0
  let h (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n
  let f (t : ℝ) (n : ℕ) : ℝ := t * (residueClass a n / (n:ℝ)^(t+1))
  have hg : Summable g := hs
  have hh : Summable h := summable_residueClass_non_primes_div a
  have small : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    have pointwise (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have nonzero (x : ℝ) : (n:ℝ)^(x+1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      have hc : Continuous (fun t : ℝ => f t n) := by dsimp [f]; fun_prop (disch := first | assumption | positivity)
      simpa [f] using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
    have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n, ‖f t n‖ ≤ g n + h n := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1 n
      change 0 < t at ht
      have hr := residueClass_nonneg a n
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t n by dsimp [f]; positivity)]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f,g,h]
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      by_cases prime : n.Prime
      · by_cases mem : (n:ZMod q) = a
        · have le := Real.log_le_rpow_div (Nat.cast_nonneg n) ht
          have val : residueClass a n = Real.log n := by
            simp [residueClass, mem, vonMangoldt_apply_prime prime]
          simp only [f,g,h,prime,mem,and_self,if_true,zero_div,add_zero,val]
          rw [Real.rpow_add_one hp.ne', mul_div_assoc', div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hp) hp]
          nlinarith [((le_div_iff₀ ht).mp le)]
        · simp [f,g,h,prime,mem,residueClass]
      · simp only [g,h,prime,false_and,if_false,zero_add]
        dsimp [f]
        calc
          _ ≤ residueClass a n / (n:ℝ)^(t+1) :=
            mul_le_of_le_one_left (by positivity) ht1.le
          _ ≤ _ := div_le_div_of_nonneg_left hr hp
            (Real.self_le_rpow_of_one_le one (by linarith))
    simpa using tendsto_tsum_of_dominated_convergence (hg.add hh) pointwise bound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have lower : ∀ᶠ t in 𝓝[>] (0:ℝ), (q.totient:ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1
    change 0 < t at ht
    have hbound := hC (x := t+1) ⟨by linarith, by linarith⟩
    have hscale := mul_le_mul_of_nonneg_left hbound ht.le
    simp only [add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ ht.ne'] at hscale
    simpa [f,tsum_mul_left, mul_comm] using hscale
  have lowlim : Tendsto (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by
    have hc : Continuous (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
  have contradiction := le_of_tendsto_of_tendsto lowlim small lower
  exact (inv_pos.mpr (show (0:ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).not_ge contradiction

private theorem two_sixths_inert_mass (C : ℝ) : ∃ S : Finset ℕ,
    (∀p∈S, p.Prime ∧ p%4=3) ∧ C < ∑p∈S,(1:ℝ)/p := by
  classical
  let f (i : ℕ) : ℝ := if i.Prime ∧ (i : ZMod 4)=3 then 1/i else 0
  obtain ⟨N,large⟩ : ∃ N : ℕ, C < ∑i∈range N,f i := by
    by_contra! bd
    exact two_sixths_prime_reciprocals (3 : ZMod 4) (by decide)
      (summable_of_sum_range_le (fun i => by split_ifs <;> positivity) bd)
  refine ⟨(range N).filter (fun i : ℕ => i.Prime ∧ (i:ZMod 4)=3),?_,?_⟩
  · intro p hp
    obtain ⟨prime,cast⟩ := (mem_filter.mp hp).2
    exact ⟨prime,(ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using cast)⟩
  · simpa only [f,sum_filter] using large

private theorem short_list_squares (xs : List ℕ) (len : xs.length≤2) :
    ∃ a b : ℕ, (xs.map (·^6)).sum = a^2+b^2 := by
  cases xs with
  | nil => exact ⟨0,0,rfl⟩
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x^3,0,by simp [←pow_mul]⟩
    | cons y ys =>
      cases ys with
      | nil => exact ⟨x^3,y^3,by simp [←pow_mul]⟩
      | cons z zs => simp at len

/-- Local representations by at most two sixth powers imply an actual
representation by two integer squares. For each inert prime, precision one
beyond its valuation in the target determines the parity of that valuation. -/
theorem two_sixths_imply_two_squares {n r : ℕ} (hr : r≤2)
    (all : ∀ M : ℕ, 0<M → ∃xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD M]) :
    ∃ a b : ℕ, n=a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p pf inert
  obtain ⟨hp,dv,nz⟩ := Nat.mem_primeFactors.mp pf
  let v := padicValNat p n
  obtain ⟨xs,len,cong⟩ := all (p^(v+1)) (pow_pos hp.pos _)
  let s := (xs.map (·^6)).sum
  change s ≡ n [MOD p^(v+1)] at cong
  have top : ¬p^(v+1)∣s := fun d => by
    have high := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mp ((cong.dvd_iff (dvd_refl _)).mp d)
    change v+1≤v at high
    omega
  have ns : s≠0 := fun e => top (e ▸ dvd_zero _)
  have low : p^v∣s := (cong.dvd_iff (pow_dvd_pow p (Nat.le_succ v))).mpr
    ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mpr (le_refl v))
  have e : padicValNat p s=v := by
    have below := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ns).mp low
    have above := mt (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ns).mpr top
    omega
  have ps := (cong.dvd_iff (dvd_pow_self p (Nat.succ_ne_zero v))).mpr dv
  have ev := Nat.eq_sq_add_sq_iff.mp (short_list_squares xs (len ▸ hr)) p
    (Nat.mem_primeFactors.mpr ⟨hp,ps,ns⟩) inert
  change Even (padicValNat p s) at ev
  rw [e] at ev
  exact ev

/-- The targets representable at every modulus by at most two distinct positive
sixth powers have natural density zero. -/
theorem sparse_two_sixths_density {r : ℕ} (hr : r≤2) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀M : ℕ, 0<M →
      ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M])).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨S,inert,mass⟩ := two_sixths_inert_mass (-2*Real.log (ε/2))
  let F (p : ℕ) := ((range (p-1)).image fun i => p*(i+1))
  let A (p : ℕ) := range (p^2) \ F p
  have excluded (p : ℕ) (hp : p∈S) : F p ⊆ range (p^2) := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have bound := mem_range.mp hi
    apply mem_range.mpr
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (inert p hp).1.pos
  have size (p : ℕ) (hp : p∈S) : (A p).card=p^2-(p-1) := by
    have pp := (inert p hp).1.pos
    dsimp only [A]
    rw [card_sdiff_of_subset (excluded p hp),card_range]
    dsimp only [F]
    rw [card_image_of_injective _ (by
      intro i j eq
      exact Nat.add_right_cancel (Nat.mul_left_cancel pp eq)),card_range]
  have valid (p : ℕ) (hp : p∈S) {n : ℕ} (squares : ∃a b : ℕ,n=a^2+b^2) : n%(p^2)∈A p := by
    obtain ⟨pr,mod4⟩ := inert p hp
    apply mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos pr.pos _)),?_⟩
    rintro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    have d : p∣n := ((Nat.mod_modEq n (p^2)).dvd_iff (dvd_pow_self p (by decide : 2≠0))).mp
      (eq ▸ dvd_mul_right p (i+1))
    have no : ¬p^2∣n := fun dv => by
      rw [Nat.mod_eq_zero_of_dvd dv] at eq
      exact (Nat.mul_pos pr.pos (Nat.succ_pos i)).ne' eq
    have nz : n≠0 := fun e => no (e ▸ dvd_zero _)
    have v := Nat.eq_sq_add_sq_iff.mp squares p (Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩) mod4
    obtain ⟨j,even⟩ := v
    have first := (Nat.pow_dvd_iff_le_padicValNat pr.ne_one nz).mp (show p^1∣n by simpa using d)
    have last := mt (Nat.pow_dvd_iff_le_padicValNat pr.ne_one nz).mpr no
    omega
  let localMass (p : ℕ) : ℝ := (A p).card/(p^2:ℕ)
  have bound : ∏ p∈S,localMass p < ε/2 := calc
    _ ≤ ∏p∈S,Real.exp (-(1/(p:ℝ))/2) := by
      apply prod_le_prod (fun p _ => by dsimp [localMass]; positivity)
      intro p hp
      have h2 := (inert p hp).1.two_le
      have h : (2:ℝ)≤p := by exact_mod_cast h2
      have sub : p-1 ≤ p^2 := by nlinarith [Nat.sub_le p 1]
      dsimp only [localMass]
      rw [size p hp,Nat.cast_sub sub,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,Nat.cast_pow]
      apply le_trans _ (Real.add_one_le_exp _)
      have pp : (0:ℝ)<p := by linarith
      field_simp
      nlinarith
    _ = Real.exp (-(∑p∈S,(1:ℝ)/p)/2) := by rw [←Real.exp_sum,←sum_div,sum_neg_distrib]
    _ < ε/2 := by rw [←Real.exp_log (half_pos pos)]; apply Real.exp_lt_exp.mpr; linarith only [mass]
  have hz := coprime_periodic_density (ι:=S) (fun i => i.val^2)
    (fun i => pow_pos (inert _ i.property).1.pos _)
    (fun i j eq => Nat.coprime_pow_primes _ _ (inert _ i.property).1 (inert _ j.property).1
      (fun e => eq (Subtype.ext e))) (fun i => A i.val)
    (fun i a ha => mem_range.mp (mem_sdiff.mp ha).1)
  have freq : Tendsto (fun N : ℕ => (((range N).filter (fun n => ∀p∈S,n%(p^2)∈A p)).card:ℝ)/N)
      atTop (𝓝 (∏p∈S,localMass p)) := by
    change Tendsto _ _ (𝓝 (∏p∈S, (fun i : ℕ => ((A i).card:ℝ)/(i^2:ℕ)) p))
    rw [←prod_coe_sort]
    simpa only [Subtype.forall] using hz
  filter_upwards [freq.eventually (gt_mem_nhds (bound.trans (half_lt_self pos)))] with N hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hN
  apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro n hn
  obtain ⟨inside,all⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨inside,fun p hp => valid p hp ?_⟩
  apply two_sixths_imply_two_squares hr
  intro M positive
  obtain ⟨xs,len,_,_,eq⟩ := all M positive
  exact ⟨xs,len,eq⟩

/-- The distribution of the least number of distinct positive sixth-power
bases needed modulo every positive modulus. Its cumulative distribution is
zero through two summands and reaches one at nine. -/
theorem local_waring_distribution (r : ℕ) :
    let soluble (t n : ℕ) : Prop := ∀ M : ℕ, 0 < M → ∃ xs : List ℕ,
      xs.length=t ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]
    let cumulative (t : ℕ) : ℝ := match t with
      | 0 | 1 | 2 => 0
      | 3 => 3541545844149502791556339973113365665423073391/184872344444717896717280061747490905411637739520
      | 4 => 601212171/6946728776
      | 5 => 471625/2209168
      | 6 => 9261/21242
      | 7 => 9/13
      | 8 => 81/91
      | _ => 1
    Tendsto (fun N : ℕ => (((Finset.range N).filter (soluble r)).card:ℝ)/N)
        atTop (𝓝 (cumulative r)) ∧
      Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
          IsLeast {t : ℕ | soluble t n} (r+1)).card:ℝ)/N)
        atTop (𝓝 (cumulative (r+1)-cumulative r)) := by
  intro soluble cumulative
  classical
  have mono {a b n : ℕ} (le : a≤b) (h : soluble a n) : soluble b n := by
    apply all_moduli_iff_prime_powers.mpr
    intro p hp k
    obtain ⟨xs,sz,eq⟩ := all_moduli_iff_prime_powers.mp h p hp k
    exact ⟨xs++List.replicate (b-a) 0,by simp [sz]; omega,by simpa [List.map_replicate] using eq⟩
  have cdf (t : ℕ) : Tendsto (fun N : ℕ => (((Finset.range N).filter (soluble t)).card:ℝ)/N)
      atTop (𝓝 (cumulative t)) := by
    by_cases low : t≤2
    · have h := sparse_two_sixths_density (r:=t) low
      interval_cases t <;> exact h
    by_cases med : t≤6
    · have h := all_moduli_natural_density (r:=t) (by omega) med
      interval_cases t <;> exact h
    by_cases high : t≤8
    · have h := seven_eight_natural_density (r:=t) (by omega)
      interval_cases t <;> exact h
    have one : cumulative t=1 := by
      dsimp only [cumulative]
      split <;> first | rfl | omega
    rw [one]
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN
    have every (n : ℕ) : soluble t n := all_targets_of_nine_le (by omega) n
    simp [every,(show N≠0 by omega)]
  refine ⟨cdf r,?_⟩
  have difference (N : ℕ) :
      ((Finset.range N).filter fun n => IsLeast {t : ℕ | soluble t n} (r+1)) =
        ((Finset.range N).filter (soluble (r+1))) \ ((Finset.range N).filter (soluble r)) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_sdiff]
    constructor
    · rintro ⟨lt,h⟩
      exact ⟨⟨lt,h.1⟩, fun a => Nat.not_succ_le_self _ (h.2 a.2)⟩
    · rintro ⟨⟨lt,h⟩,no⟩
      refine ⟨lt,h,?_⟩
      intro t ht
      by_contra! small
      exact no ⟨lt,mono (by omega) ht⟩
  have eq (N : ℕ) :
      (((Finset.range N).filter fun n => IsLeast {t : ℕ | soluble t n} (r+1)).card:ℝ)/N =
      (((Finset.range N).filter (soluble (r+1))).card:ℝ)/N -
        (((Finset.range N).filter (soluble r)).card:ℝ)/N := by
    have sub : ((Finset.range N).filter (soluble r)) ⊆ ((Finset.range N).filter (soluble (r+1))) := by
      intro n hn
      obtain ⟨lt,yes⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨lt,mono (Nat.le_succ _) yes⟩
    rw [difference,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),sub_div]
  simp_rw [eq]
  exact (cdf (r+1)).sub (cdf r)

private theorem ones_and_zeros {r d n : ℕ} (hd : 0 < d) (size : d≤r+1) :
    ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD d] := by
  have lt := Nat.mod_lt n hd
  exact ⟨List.replicate (n%d) 1 ++ List.replicate (r-n%d) 0,by simp; omega,
    by simpa using Nat.mod_modEq n d⟩

private theorem eight_mod_nine {xs : List ℕ} (eq : (xs.map (·^6)).sum ≡ 8 [MOD 9]) : 8≤xs.length := by
  have h := (OMA.R_oeis_a350430_R1_H2_R1.Local.count_small_units xs (p:=3) (m:=9) (by decide)
    ((OMA.R_oeis_a350430_R1_H2_R1.Local.parameters (Or.inr (Or.inl rfl))).2.2.2)).symm.trans eq
  have le := List.length_filter_le (fun t : ℕ => !(3∣t)) xs
  change (xs.filter (fun t => !(3∣t))).length %9=8 at h
  omega

private theorem eight_mod_sixteen {xs : List ℕ} (eq : (xs.map (·^6)).sum ≡ 8 [MOD 16]) : 8≤xs.length := by
  by_contra! short
  have h := (OMA.R_oeis_a350430_R1_H2_R1.Local.count_small_units xs (p:=2) (m:=8) (by decide)
    ((OMA.R_oeis_a350430_R1_H2_R1.Local.parameters (Or.inl rfl)).2.2.2)).symm.trans
      (eq.of_dvd (by decide : 8∣16))
  have le := List.length_filter_le (fun t : ℕ => !(2∣t)) xs
  change (xs.filter (fun t => !(2∣t))).length %8=0 at h
  have nil := List.length_eq_zero_iff.mp (show (xs.filter (fun t => !(2∣t))).length=0 by omega)
  have div : 16∣(xs.map (·^6)).sum := by
    apply List.dvd_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have even : 2∣x := by
      by_contra bad
      have present : x∈xs.filter (fun t => !(2∣t)) := by simp [hx,bad]
      simp [nil] at present
    exact (by decide : 16∣2^6).trans (pow_dvd_pow_of_dvd even 6)
  exact (by decide : ¬16∣8) ((eq.dvd_iff (dvd_refl _)).mp div)

/-- Seven sixth powers cover every residue precisely at the moduli avoiding
9 and 16 as divisors. Eight cover every residue precisely when 27 does not divide. -/
theorem universal_modulus_seven_eight {r M : ℕ} (hr : r=7 ∨ r=8) (hM : 0 < M) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) ↔
      (if r=7 then ¬9∣M ∧ ¬16∣M else ¬27∣M) := by
  constructor
  · intro all
    rcases hr with rfl|rfl
    · simp only [if_true]
      obtain ⟨xs,sz,_,_,eq⟩ := all 8
      constructor
      · intro dv; have := eight_mod_nine (eq.of_dvd dv); omega
      · intro dv; have := eight_mod_sixteen (eq.of_dvd dv); omega
    · simp only [show (8:ℕ)≠7 by decide,if_false]
      intro dv
      obtain ⟨xs,sz,_,_,eq⟩ := all 9
      have := nine_mod_twenty_seven (eq.of_dvd dv)
      omega
  · intro avoid n
    apply (modulus_iff_its_prime_powers hM).mpr
    intro p hp k dv
    by_cases sm : p=2 ∨ p=3 ∨ p=7
    · rcases sm with rfl|rfl|rfl
      · rcases hr with rfl|rfl
        · have forbid : ¬16∣M := (show ¬9∣M ∧ ¬16∣M by simpa using avoid).2
          have small : k<4 := by
            by_contra! large
            exact forbid ((pow_dvd_pow 2 large).trans dv)
          apply ones_and_zeros (pow_pos (by decide) k)
          exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤3)
        · exact enough_at_small (m:=8) (Or.inl rfl) (by decide) k
      · rcases hr with rfl|rfl
        · have forbid : ¬9∣M := (show ¬9∣M ∧ ¬16∣M by simpa using avoid).1
          have small : k<2 := by
            by_contra! large
            exact forbid ((pow_dvd_pow 3 large).trans dv)
          apply ones_and_zeros (pow_pos (by decide) k)
          exact (Nat.pow_le_pow_right (by decide : 0<3) (by omega : k≤1)).trans (by decide)
        · have forbid : ¬27∣M := by simpa using avoid
          have small : k<3 := by
            by_contra! large
            exact forbid ((pow_dvd_pow 3 large).trans dv)
          apply ones_and_zeros (pow_pos (by decide) k)
          exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : k≤2)
      · exact enough_at_small (m:=7) (Or.inr (Or.inr rfl)) (by omega) k
    · exact enough_at_ordinary hp (by omega) sm k

/-- Every minimum from one to nine occurs for arbitrarily large integer targets
with an actual representation by distinct positive sixth powers. The modulus 27
already certifies minimality, even against lists allowing repeated or zero bases. -/
theorem arbitrarily_large_sharp_examples {r : ℕ} (lo : 0<r) (hi : r≤9) (L : ℕ) :
    ∃ n : ℕ, L<n ∧ (∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧
        (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum=n) ∧
      ∀ ys : List ℕ, (ys.map (·^6)).sum ≡ n [MOD 27] → r≤ys.length := by
  let f (i : ℕ) := 1+27*(L+i)
  let xs := (List.range r).map f
  have sz : xs.length=r := by simp [xs]
  have distinct : xs.Nodup := List.nodup_range.map (show Function.Injective f by intro i j h; dsimp [f] at h; omega)
  have pos : ∀ x∈xs,0<x := by
    intro _ mem; obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem; dsimp [f]; omega
  let n := (xs.map (·^6)).sum
  have first : f 0 ∈ xs := List.mem_map.mpr ⟨0,List.mem_range.mpr lo,rfl⟩
  have le : (f 0)^6≤n := List.single_le_sum (fun v _ => Nat.zero_le v) _ (List.mem_map.mpr ⟨_,first,rfl⟩)
  have gt : L<n := by
    have lower := Nat.le_pow (a:=f 0) (by decide : 0<6)
    have init : L<f 0 := by dsimp [f]; omega
    omega
  have residues (ys : List ℕ) (all : ∀x∈ys,x ≡ 1 [MOD 27]) : (ys.map (·^6)).sum ≡ ys.length [MOD 27] := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have unit := (all x (by simp)).pow 6
      have rest := ih fun y hy => all y (by simp [hy])
      simpa [Nat.add_comm] using unit.add rest
  have target : n ≡ r [MOD 27] := by
    rw [←sz]
    apply residues
    intro _ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp [f,Nat.ModEq]
  refine ⟨n,gt,⟨xs,sz,distinct,pos,rfl⟩,?_⟩
  intro ys eq
  have h := eq.trans target
  by_cases nine : r=9
  · rw [nine] at h ⊢
    exact nine_mod_twenty_seven h
  have c := (OMA.R_oeis_a350430_R1_H2_R1.Local.count_small_units ys (p:=3) (m:=9) (by decide)
    ((OMA.R_oeis_a350430_R1_H2_R1.Local.parameters (Or.inr (Or.inl rfl))).2.2.2)).symm.trans
      (h.of_dvd (by decide : 9∣27))
  have lim := List.length_filter_le (fun t : ℕ => !(3∣t)) ys
  change (ys.filter (fun t => !(3∣t))).length%9=r%9 at c
  omega

/-- Zero summands cover every residue only at modulus one; one summand covers
every residue only at moduli one and two. -/
theorem universal_modulus_zero_one {r M : ℕ} (tiny : r≤1) (hM : 0 < M) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) ↔ M≤r+1 := by
  constructor
  · intro h
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · obtain ⟨xs,sz,_,_,eq⟩ := h 1
      obtain rfl := List.length_eq_zero_iff.mp sz
      have dv : M∣1 := Nat.modEq_zero_iff_dvd.mp (by simpa using eq.symm)
      exact Nat.le_of_dvd (by decide) dv
    · by_contra! big
      have every (t n : ℕ) (dt : t∣M) : ∃x : ℕ,x^6 ≡ n [MOD t] := by
        obtain ⟨xs,sz,_,_,eq⟩ := h n
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp sz
        exact ⟨x,by simpa using eq.of_dvd dt⟩
      have four : ¬4∣M := by
        intro dv
        obtain ⟨x,eq⟩ := every 4 2 dv
        have no : ∀a : Fin 4,a.val^6%4≠2 := by decide
        exact (show x^6%4≠2 by simpa [Nat.pow_mod] using no ⟨x%4,Nat.mod_lt _ (by decide)⟩) eq
      let t := if 2∣M then M/2 else M
      have props : 1<t ∧ ¬2∣t ∧ t∣M := by
        dsimp only [t]; split <;> constructor <;> first | omega | exact ⟨by omega,Nat.div_dvd_of_dvd (by assumption)⟩ | exact ⟨by assumption,dvd_refl _⟩
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show t≠1 by omega)
      have ne : p≠2 := fun e => props.2.1 (e ▸ dv)
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,ns⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rwa [ringChar.eq (ZMod p) p])
      obtain ⟨x,eq⟩ := every p a.val (dv.trans props.2.2)
      have ex := (ZMod.natCast_eq_natCast_iff ..).mpr eq
      simp only [Nat.cast_pow,ZMod.natCast_zmod_val] at ex
      exact ns ⟨(x:ZMod p)^3,by rw [←ex]; ring⟩
  · intro bound n
    obtain ⟨xs,sz,eq⟩ := ones_and_zeros (n:=n) hM bound
    have lift := OMA.R_oeis_a350430_R1_H2_R1.Local.distinct_positive_iff (r:=r) (k:=1) (n:=n) hM
    simp only [pow_one] at lift
    exact lift.mp ⟨xs,sz,eq⟩

private theorem small_residue_le_length {p m n : ℕ} {xs : List ℕ}
    (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))
    (eq : (xs.map (·^6)).sum ≡ n [MOD m]) : n%m ≤ xs.length := by
  have prm := OMA.R_oeis_a350430_R1_H2_R1.Local.parameters rule
  have greater : 1 < m := by omega
  have hc := (OMA.R_oeis_a350430_R1_H2_R1.Local.count_small_units xs greater prm.2.2.2).symm.trans eq
  calc
    n % m = (xs.filter (fun t => !(p∣t))).length % m := hc.symm
    _ ≤ _ := (Nat.mod_le _ _).trans (List.length_filter_le _ _)

/-- At most six sixth powers miss residue 7 at every modulus divisible by 8 or 9. -/
theorem low_small_modulus_necessary {r M : ℕ} (hr : r ≤ 6)
    (hit : ∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD M]) :
    ¬8∣M ∧ ¬9∣M := by
  obtain ⟨xs, len, eq⟩ := hit 7
  constructor
  · intro dv
    have := small_residue_le_length (Or.inl rfl) (eq.of_dvd dv)
    omega
  · intro dv
    have := small_residue_le_length (Or.inr (Or.inl rfl)) (eq.of_dvd dv)
    omega

/-- For three through six summands, the allowed powers of 2 and 3 are exactly
1, 2, 4 and 1, 3, respectively. -/
theorem low_small_prime_powers {r p k : ℕ} (lo : 3 ≤ r) (hi : r ≤ 6) (hp : p=2 ∨ p=3) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]) ↔
      ¬8∣p^k ∧ ¬9∣p^k := by
  refine ⟨low_small_modulus_necessary hi, ?_⟩
  rintro ⟨h8,h9⟩ n
  rcases hp with rfl | rfl
  · have small : k < 3 := by
      by_contra! bad
      exact h8 (pow_dvd_pow 2 bad)
    apply ones_and_zeros (pow_pos (by decide) k)
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤2)).trans (by omega)
  · have small : k < 2 := by
      by_contra! bad
      exact h9 (pow_dvd_pow 3 bad)
    apply ones_and_zeros (pow_pos (by decide) k)
    exact (Nat.pow_le_pow_right (by decide : 0<3) (by omega : k≤1)).trans (by omega)

private theorem seven_mod_forty_nine {xs : List ℕ} (eq : (xs.map (·^6)).sum ≡ 7 [MOD 49]) :
    7 ≤ xs.length := by
  by_contra! short
  have p := OMA.R_oeis_a350430_R1_H2_R1.Local.parameters (Or.inr (Or.inr rfl) : (7,7)=(2,8) ∨ (7,7)=(3,9) ∨ (7,7)=(7,7))
  have hc := (OMA.R_oeis_a350430_R1_H2_R1.Local.count_small_units xs p.1 p.2.2.2).symm.trans (eq.of_dvd (by decide : 7∣49))
  change (xs.filter (fun t => !(7∣t))).length % 7 = 0 at hc
  have le := List.length_filter_le (fun t : ℕ => !(7∣t)) xs
  have zero := List.length_eq_zero_iff.mp (show (xs.filter (fun t => !(7∣t))).length = 0 by omega)
  have div : 49 ∣ (xs.map (·^6)).sum := by
    apply List.dvd_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have dx : 7∣x := by
      by_contra bad
      have h : x ∈ xs.filter (fun t => !(7∣t)) := by simp [hx,bad]
      simp [zero] at h
    exact (by decide : 49∣7^6).trans (pow_dvd_pow_of_dvd dx 6)
  exact (by decide : ¬49∣7) ((eq.dvd_iff (dvd_refl _)).mp div)

/-- Through five summands residue 6 already fails modulo 7; with six summands
the first obstruction is residue 7 modulo 49. -/
theorem low_seven_powers {r k : ℕ} (lo : 3 ≤ r) (hi : r ≤ 6) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD 7^k]) ↔
      ¬(if r=6 then 49 else 7) ∣ 7^k := by
  by_cases six : r=6
  · subst r
    simp only [if_true]
    constructor
    · intro hit bad
      obtain ⟨xs, len, eq⟩ := hit 7
      have := seven_mod_forty_nine (eq.of_dvd bad)
      omega
    · intro ok n
      have small : k < 2 := by
        by_contra! bad
        exact ok (pow_dvd_pow 7 bad)
      exact ones_and_zeros (pow_pos (by decide) k)
        ((Nat.pow_le_pow_right (by decide : 0<7) (by omega : k≤1)).trans (by decide))
  · simp only [if_neg six]
    constructor
    · intro hit bad
      obtain ⟨xs, len, eq⟩ := hit 6
      have := small_residue_le_length (Or.inr (Or.inr rfl)) (eq.of_dvd bad)
      omega
    · intro ok n
      have hk : k=0 := by
        by_contra! bad
        exact ok (dvd_pow_self 7 bad)
      subst k
      exact ones_and_zeros (by decide) (by simp)

private theorem sixth_dvd_of_missing_unit {p r n : ℕ} {xs : List ℕ} (len : xs.length = r)
    (m : (xs.map (·^6)).sum ≡ n [MOD p]) (missing : ¬ (∃ x : ℕ, ¬p∣x ∧ ∃ tail : List ℕ, tail.length+1=r ∧
      x^6+(tail.map (·^6)).sum ≡ n [MOD p])) :
    p^6 ∣ (xs.map (·^6)).sum := by
  apply List.dvd_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  apply pow_dvd_pow_of_dvd
  by_contra bad
  obtain ⟨a,b,parts⟩ := List.append_of_mem hx
  subst xs
  exact missing ⟨x,bad,a++b,by simpa [Nat.add_assoc] using len,
    by simpa only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using m⟩

/-- If a zero sum modulo p always uses multiples of p, the residue p modulo p² is missing. -/
theorem prime_square_obstructed_of_zero_missing {p r : ℕ} (hp : p.Prime)
    (missing : ¬ ∃ x : ℕ, ¬p∣x ∧ ∃ xs : List ℕ, xs.length+1=r ∧
      x^6+(xs.map (·^6)).sum ≡ 0 [MOD p]) :
    ¬ ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ p [MOD p^2] := by
  rintro ⟨xs,len,m⟩
  have small := (m.of_dvd (dvd_pow_self p (by decide : 2≠0))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
  have div := (m.dvd_iff (dvd_refl _)).mp
    ((pow_dvd_pow p (by decide : 2≤6)).trans (sixth_dvd_of_missing_unit len small missing))
  have le := Nat.le_of_dvd hp.pos div
  nlinarith [hp.two_le]

private theorem universal_of_missing_table {p r k : ℕ} (hp : p.Prime) (cop : p.Coprime 6)
    (E : List ℕ) (bd : ∀ u∈E, u<p) (table : ∀ n, (∃ x : ℕ, ¬p∣x ∧ ∃ tail : List ℕ, tail.length+1=r ∧
      x^6+(tail.map (·^6)).sum ≡ n [MOD p]) ↔ n%p∉E) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]) ↔
      k=0 ∨ ((∀ u∈E, u=0) ∧ (k=1 ∨ 0∉E)) := by
  constructor
  · intro all
    by_cases zero : k=0
    · exact Or.inl zero
    right
    constructor
    · intro u hu
      obtain ⟨xs,len,m⟩ := all u
      have hit := m.of_dvd (dvd_pow_self p zero)
      have red := Nat.mod_eq_of_lt (bd u hu)
      have singular := sixth_dvd_of_missing_unit len hit
        (fun row => (table u).mp row (by rwa [red]))
      have dv := (hit.dvd_iff (dvd_refl p)).mp ((dvd_pow_self p (by decide : 6≠0)).trans singular)
      exact red.symm.trans (Nat.mod_eq_zero_of_dvd dv)
    · by_cases one : k=1
      · exact Or.inl one
      right
      intro absent
      have miss : ¬ (∃ x : ℕ, ¬p∣x ∧ ∃ tail : List ℕ, tail.length+1=r ∧
      x^6+(tail.map (·^6)).sum ≡ 0 [MOD p]) := fun row => (table 0).mp row (by simpa using absent)
      obtain ⟨xs,len,m⟩ := all p
      exact prime_square_obstructed_of_zero_missing hp miss
        ⟨xs,len,m.of_dvd (pow_dvd_pow p (by omega : 2≤k))⟩
  · rintro (rfl|⟨onlyZero,prec⟩) n
    · exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq,Nat.mod_one]⟩
    · by_cases bad : n%p∈E
      · have z := onlyZero _ bad
        have one := prec.resolve_right (fun miss => miss (z ▸ bad))
        subst k
        exact ⟨List.replicate r 0,by simp,by simp [Nat.ModEq,z]⟩
      · exact primitive_lifts hp cop ((table n).mpr bad) k

set_option maxRecDepth 4000 in
/-- The exceptional ordinary primes have two distinct cutoffs. A missing nonzero
residue already rules out the prime; a sole missing primitive zero rules out its square. -/
theorem exceptional_prime_powers_iff {p r k : ℕ}
    (pRow : p∈([13,19,31,67,79,139,223] : List ℕ)) (lo : 3≤r) (hi : r≤6) :
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]) ↔
      k=0 ∨ ((r,p)∉[(3,13),(3,19),(3,31),(4,13),(5,13)] ∧
        (k=1 ∨ (r,p)∉[(3,67),(3,79),(3,139),(3,223),(4,31)])) := by
  let E (r p : ℕ) : List ℕ := match r,p with
    | 3,13 => [4,5,6,7,8,9]
    | 3,19 => [5,16,17]
    | 3,31 => [0,15,23,27,29,30]
    | 3,67 | 3,79 | 3,139 | 3,223 => [0]
    | 4,13 => [5,6,7,8]
    | 4,31 => [0]
    | 5,13 => [6,7]
    | _,_ => []
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pRow
  have info : p.Prime ∧ p.Coprime 6 ∧ 5≤p ∧ p≤1297 ∧ p≠7 := by
    rcases pRow with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨hp,cop,low,top,n7⟩ := info
  have rows : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  have bound : ∀ u∈E r p, u<p := by
    rcases pRow with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases rows with rfl|rfl|rfl|rfl <;> simp [E]
  rw [universal_of_missing_table hp cop (E r p) bound (fun n =>
    (primitive_residues_iff hp.pos (by omega : 0<r)).trans
      (finite_exception_table hp low top n7 lo hi (Nat.mod_lt n hp.pos)))]
  rcases pRow with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rows with rfl|rfl|rfl|rfl <;> simp [E]

/-- Outside the small and exceptional primes, every residue lifts for three to six summands. -/
private theorem low_unlisted_prime {p r : ℕ} (hp : p.Prime) (lo : 3 ≤ r) (hi : r ≤ 6)
    (small : ¬ (p=2 ∨ p=3 ∨ p=7)) (unlisted : p ∉ ([13,19,31,67,79,139,223] : List ℕ))
    (k n : ℕ) : ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  have low : 5≤p := by
    have := hp.two_le
    have h4 : p≠4 := by rintro rfl; norm_num at hp
    omega
  have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun d => by
    rcases hp.dvd_mul.mp (show p∣2*3 from d) with v|v
    · have := Nat.le_of_dvd (by decide : 0<2) v; omega
    · have := Nat.le_of_dvd (by decide : 0<3) v; omega)
  apply primitive_lifts hp cop _ k
  by_cases top : p≤1297
  · apply (primitive_residues_iff hp.pos (by omega : 0<r)).mpr
    apply (finite_exception_table hp low top (by omega) lo hi (Nat.mod_lt n hp.pos)).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at unlisted
    dsimp only
    split <;> simp_all
  · exact large_primitive hp (by omega) lo

set_option maxRecDepth 4000 in
/-- These and only these divisors prevent universality of a fixed positive modulus for
three through six sixth powers, even when the summands must be positive and distinct. -/
theorem universal_modulus_three_six {r M : ℕ} (lo : 3≤r) (hi : r≤6) (hM : 0<M) :
    let forbidden : List ℕ := match r with
      | 3 => [8,9,7,13,19,31,67^2,79^2,139^2,223^2]
      | 4 => [8,9,7,13,31^2]
      | 5 => [8,9,7,13]
      | _ => [8,9,49]
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) ↔ ∀ b∈forbidden, ¬b∣M := by
  intro forbidden
  let first : List (ℕ×ℕ) := [(3,13),(3,19),(3,31),(4,13),(5,13)]
  let square : List (ℕ×ℕ) := [(3,67),(3,79),(3,139),(3,223),(4,31)]
  let tested : List ℕ := [13,19,31,67,79,139,223]
  have pFirst : ∀ x∈first, x.2∈tested := by decide
  have pSquare : ∀ x∈square, x.2∈tested := by decide
  have prime : ∀ p∈tested, Nat.Prime p := by decide
  let W (p k : ℕ) := ∀ n : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
  have rows {p k : ℕ} (row : p∈tested) : W p k ↔
      k=0 ∨ ((r,p)∉first ∧ (k=1 ∨ (r,p)∉square)) := exceptional_prime_powers_iff row lo hi
  have transcribe : (¬8∣M ∧ ¬9∣M ∧ ¬(if r=6 then 49 else 7)∣M ∧
      (∀ p, (r,p)∈first → ¬p∣M) ∧ (∀ p, (r,p)∈square → ¬p^2∣M)) ↔
      ∀ b∈forbidden, ¬b∣M := by
    interval_cases r <;> simp [forbidden,first,square,or_imp,forall_and,and_assoc]
  rw [←transcribe]
  constructor
  · intro all
    have each {p k : ℕ} (hp : Nat.Prime p) (dvd : p^k∣M) : W p k :=
      fun n => (modulus_iff_its_prime_powers hM).mp (all n) p hp k dvd
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro dvd
      exact ((low_small_prime_powers (p:=2) (k:=3) lo hi (Or.inl rfl)).mp
        (each Nat.prime_two dvd)).1 (by decide)
    · intro dvd
      exact ((low_small_prime_powers (p:=3) (k:=2) lo hi (Or.inr rfl)).mp
        (each Nat.prime_three dvd)).2 (by decide)
    · intro dvd
      let k := if r=6 then 2 else 1
      have pow : 7^k = (if r=6 then 49 else 7) := by dsimp [k]; split <;> decide
      exact ((low_seven_powers (k:=k) lo hi).mp (each (by decide : Nat.Prime 7) (pow ▸ dvd)))
        (pow ▸ dvd_refl _)
    · intro p mem dvd
      have row := pFirst (r,p) mem
      have ev := (rows (k:=1) row).mp (each (prime p row) (by simpa using dvd))
      exact (ev.resolve_left (by decide)).1 mem
    · intro p mem dvd
      have row := pSquare (r,p) mem
      have ev := (rows (k:=2) row).mp (each (prime p row) dvd)
      exact ((ev.resolve_left (by decide)).2.resolve_left (by decide)) mem
  · rintro ⟨two,three,seven,singles,squares⟩ n
    apply (modulus_iff_its_prime_powers hM).mpr
    intro p hp k dvd
    by_cases sm : p=2 ∨ p=3 ∨ p=7
    · rcases sm with h|h|rfl
      · exact ((low_small_prime_powers lo hi (Or.inl h)).mpr
          ⟨fun v => two (v.trans dvd),fun v => three (v.trans dvd)⟩) n
      · exact ((low_small_prime_powers lo hi (Or.inr h)).mpr
          ⟨fun v => two (v.trans dvd),fun v => three (v.trans dvd)⟩) n
      · exact ((low_seven_powers lo hi).mpr (fun v => seven (v.trans dvd))) n
    by_cases row : p∈tested
    · apply (rows row).mpr _ n
      by_cases zero : k=0
      · exact Or.inl zero
      right
      refine ⟨fun mem => singles p mem ((dvd_pow_self p zero).trans dvd),?_⟩
      by_cases one : k=1
      · exact Or.inl one
      · exact Or.inr (fun mem => squares p mem ((pow_dvd_pow p (by omega : 2≤k)).trans dvd))
    · exact low_unlisted_prime hp lo hi sm row k n

private theorem binary_mask_excludes {p t mask : ℕ} (hp : 0 < p)
    (test : ∀ a : Fin p, mask.testBit (a.val^6%p) = true ∧
      mask.testBit ((t+p-a.val^6%p)%p) = false) (x y : ℕ) :
    ¬ x^6+y^6 ≡ t [MOD p] := by
  have bit (z : ℕ) : mask.testBit (z^6%p) = true ∧
      mask.testBit ((t+p-z^6%p)%p) = false := by
    have e : (z%p)^6%p=z^6%p := (Nat.mod_modEq z p).pow 6
    exact (by simpa only [e] using test ⟨z%p,Nat.mod_lt _ hp⟩)
  intro hit
  let a := x^6%p
  have ha : a<p := Nat.mod_lt _ hp
  have left : a+y^6 ≡ t [MOD p] := ((Nat.mod_modEq (x^6) p).add_right _).trans hit
  have right : a+(t+p-a) ≡ t [MOD p] := by
    rw [show a+(t+p-a)=t+p by omega]
    simp [Nat.ModEq]
  have eq : y^6%p=(t+p-a)%p := Nat.ModEq.add_left_cancel' a (left.trans right.symm)
  have yes := (bit y).1
  rw [eq] at yes
  exact Bool.noConfusion (yes.symm.trans (bit x).2)

set_option maxRecDepth 16000 in
/-- An explicit residue missed by two sixth powers at each listed prime.
The mask contains every sixth power modulo p and none of their complements relative to t. -/
theorem binary_exception_row_missing {p t : ℕ} (row : (p,t)∈[(7,3),(13,3),(19,4),(31,7),(37,3),(43,6),(61,5),(67,3),(73,13),(79,12),(109,6),(139,8),(223,13)]) :
    ∀ x y : ℕ, ¬ x^6+y^6 ≡ t [MOD p] := by
  have cert : 0<p ∧ ∃ mask : ℕ, ∀ a : Fin p, mask.testBit (a.val^6%p) = true ∧
      mask.testBit ((t+p-a.val^6%p)%p) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with e|e|e|e|e|e|e|e|e|e|e|e|e <;> cases e
    · exact ⟨by decide,3,by decide⟩
    · exact ⟨by decide,4099,by decide⟩
    · exact ⟨by decide,2179,by decide⟩
    · exact ⟨by decide,65815,by decide⟩
    · exact ⟨by decide,68920806403,by decide⟩
    · exact ⟨by decide,2233385158675,by decide⟩
    · exact ⟨by decide,1445657696724320779,by decide⟩
    · exact ⟨by decide,23634891944006566403,by decide⟩
    · exact ⟨by decide,5958298969127033766667,by decide⟩
    · exact ⟨by decide,207530445072488465667,by decide⟩
    · exact ⟨by decide,365093281261989201443205203165203,by decide⟩
    · exact ⟨by decide,3445447316520863894119039954997328478275,by decide⟩
    · exact ⟨by decide,1645805858208269431049490605493740128441192135317688361647587735,by decide⟩
  obtain ⟨hp,mask,test⟩ := cert
  exact binary_mask_excludes hp test

/-- Every prime in the exceptional binary list misses a strictly positive residue. -/
theorem binary_exception_missing {p : ℕ} (hp : p∈([7,13,19,31,37,43,61,67,73,79,109,139,223] : List ℕ)) :
    ∃ t : ℕ, 0<t ∧ t<p ∧ ∀ x y : ℕ, ¬ x^6+y^6 ≡ t [MOD p] := by
  let rows : List (ℕ×ℕ) := [(7,3),(13,3),(19,4),(31,7),(37,3),(43,6),(61,5),(67,3),(73,13),(79,12),(109,6),(139,8),(223,13)]
  have member : p ∈ rows.map Prod.fst := hp
  obtain ⟨⟨q,t⟩,ht,eq⟩ := List.mem_map.mp member
  change q=p at eq
  subst q
  have bounds : ∀ a ∈ rows, 0<a.2 ∧ a.2<a.1 := by simp [rows]
  exact ⟨t,(bounds _ ht).1,(bounds _ ht).2,binary_exception_row_missing ht⟩

/-- Complete classification of the moduli at which two distinct positive
sixth-power bases suffice for every target. -/
theorem universal_modulus_two {M : ℕ} (hM : 0 < M) :
    let exceptions : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
    (∀ n : ℕ, ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) ↔
    ¬4∣M ∧ ¬9∣M ∧ (∀p∈exceptions,¬p∣M) ∧ ∀p:ℕ,p.Prime → p%4=3 → ¬p^2∣M := by
  intro exceptions
  constructor
  · intro universal
    have pair (d n : ℕ) (dv : d∣M) : ∃ x y : ℕ, x^6+y^6 ≡ n [MOD d] := by
      obtain ⟨xs,len,_,_,eq⟩ := universal n
      match xs with
      | [x,y] => exact ⟨x,y,by simpa using eq.of_dvd dv⟩
      | [] | [_] | _::_::_::_ => simp_all
    have bad (d : ℕ) (hd : 3<d) (divs : ∀x:ℕ, x^6%d=0 ∨ x^6%d=1) : ¬d∣M := by
      intro dv
      obtain ⟨x,y,eq⟩ := pair d 3 dv
      change (x^6+y^6)%d=3%d at eq
      rw [Nat.add_mod,Nat.mod_eq_of_lt hd] at eq
      rcases divs x with a|a <;> rcases divs y with b|b <;> rw [a,b,Nat.mod_eq_of_lt (by omega)] at eq <;> omega
    refine ⟨bad 4 (by decide) ?_,bad 9 (by decide) ?_,?_,?_⟩
    · intro x
      have h : ∀a:Fin 4,a.val^6%4=0 ∨ a.val^6%4=1 := by decide
      simpa [Nat.pow_mod] using h ⟨x%4,Nat.mod_lt _ (by decide)⟩
    · intro x
      have h : ∀a:Fin 9,a.val^6%9=0 ∨ a.val^6%9=1 := by decide
      simpa [Nat.pow_mod] using h ⟨x%9,Nat.mod_lt _ (by decide)⟩
    · intro p mem dv
      obtain ⟨t,_,_,miss⟩ := binary_exception_missing mem
      obtain ⟨x,y,eq⟩ := pair p t dv
      exact miss x y eq
    · intro p hp inert div
      obtain ⟨x,y,eq⟩ := pair (p^2) p div
      have hit : p∣x^6+y^6 := (eq.dvd_iff (dvd_pow_self p (by decide : 2≠0))).mpr (dvd_refl _)
      have dx := inert_coordinate_dvd hp inert hit
      have dy := inert_coordinate_dvd hp inert (x:=y) (y:=x) (add_comm (x^6) (y^6) ▸ hit)
      have bad : p^2∣p := (eq.dvd_iff (dvd_refl _)).mp (dvd_add
        ((pow_dvd_pow p (by decide : 2≤6)).trans (pow_dvd_pow_of_dvd dx 6))
        ((pow_dvd_pow p (by decide : 2≤6)).trans (pow_dvd_pow_of_dvd dy 6)))
      have := Nat.le_of_dvd hp.pos bad
      have bound := Nat.pow_lt_pow_right hp.one_lt (by decide : 1<2)
      simp only [pow_one] at bound
      omega
  · rintro ⟨two,three,ordinary,good⟩ n
    apply (modulus_iff_its_prime_powers hM).mpr
    intro p hp k div
    by_cases sm : p=2 ∨ p=3
    · have small : k≤1 := by
        by_contra! large
        rcases sm with rfl|rfl
        · exact two ((pow_dvd_pow 2 large).trans div)
        · exact three ((pow_dvd_pow 3 large).trans div)
      exact ones_and_zeros (pow_pos hp.pos _) ((Nat.pow_le_pow_right hp.pos small).trans
        (by rcases sm with rfl|rfl <;> decide))
    by_cases zero : k=0
    · exact ones_and_zeros (pow_pos hp.pos _) (by simp [zero])
    have kp : 0<k := Nat.pos_of_ne_zero zero
    have pM := (dvd_pow_self p zero).trans div
    have outside : p∉exceptions := fun mem => ordinary p mem pM
    have hn : 5≤p := by
      have four : p≠4 := by rintro rfl; norm_num at hp
      have := hp.two_le; omega
    have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun dv => by
      rcases hp.dvd_mul.mp (show p∣2*3 from dv) with d|d
      · exact sm (Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one))
      · exact sm (Or.inr ((Nat.prime_three.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one)))
    let : Fact p.Prime := ⟨hp⟩
    have lift (x y : ZMod p) (nonzero : x≠0) (eq : x^6+y^6=n) :
        ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
      apply primitive_lifts hp cop (n:=n) (r:=2) _ k
      have unit : ¬p∣x.val := fun dv => nonzero (by simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff ..).mpr dv)
      refine ⟨x.val,unit,[y.val],rfl,?_⟩
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa using eq
    by_cases nz : (n:ZMod p)≠0
    · by_cases top : p≤1297
      · obtain ⟨x,y,hx,eq⟩ := binary_small_nonzero hp hn top outside nz
        exact lift x y hx eq
      · obtain ⟨x,y,hx,_,eq⟩ := SixthGoodPrimes.two_unit_sixths_of_large hp (by omega) nz
        exact lift x y hx eq
    have zer : (n:ZMod p)=0 := not_ne_iff.mp nz
    by_cases inert : p%4=3
    · have low : k≤1 := by
        by_contra! large; exact good p hp inert ((pow_dvd_pow p large).trans div)
      have one : k=1 := by omega
      refine ⟨[0,0],rfl,?_⟩
      simpa [one] using (Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff ..).mp zer)).symm
    · obtain ⟨y,square⟩ := (FiniteField.isSquare_neg_one_iff (F:=ZMod p)).mpr (by simpa using inert)
      apply lift 1 y one_ne_zero
      rw [zer,one_pow,show y^6=(y*y)^3 by ring,←square]
      ring

/-- The natural density of integers avoiding divisibility by each of finitely
many pairwise coprime moduli is the product of their individual densities. -/
private theorem avoid_divisors_density (S : Finset ℕ) (pos : ∀d∈S,0<d)
    (cop : ∀a∈S,∀b∈S,a≠b → a.Coprime b) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => ∀d∈S,¬d∣n).card:ℝ)/N)
      atTop (𝓝 (∏d∈S, ((d-1:ℕ):ℝ)/d)) := by
  classical
  let D (i : S) := (Finset.range i.val).erase 0
  have eq (i : S) (n : ℕ) : n%i.val∈D i ↔ ¬ i.val∣n := by
    simp [D,Nat.mod_lt _ (pos _ i.property),Nat.dvd_iff_mod_eq_zero]
  have size (i : S) : (D i).card = i.val-1 := by
    dsimp only [D]; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (pos _ i.property)),Finset.card_range]
  have h := coprime_periodic_density (fun i : S => i.val) (fun i => pos _ i.property)
    (fun i j ne => cop _ i.property _ j.property (fun e => ne (Subtype.ext e))) D
    (fun _ _ mem => Finset.mem_range.mp (Finset.mem_erase.mp mem).2)
  have changeIndex := Finset.prod_coe_sort S (fun d : ℕ => ((d-1:ℕ):ℝ)/d)
  rw [←changeIndex]
  simpa only [eq,size,Subtype.forall] using h

/-- Natural density of positive moduli for which every target admits a sum of
the specified number of distinct positive sixth-power bases. -/
theorem universal_modulus_density {r : ℕ} (lo : 3≤r) (hi : r≤8) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun M => 0 < M ∧ ∀ n : ℕ,
      ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]).card:ℝ)/N)
      atTop (𝓝 (match r with
      | 3 => 8940996961763328000/15854713893811669549
      | 4 => 7680/12493
      | 5 => 8/13
      | 6 => 16/21
      | 7 => 5/6
      | _ => 26/27)) := by
  classical
  let bad (t : ℕ) : List ℕ := match t with
    | 3 => [8,9,7,13,19,31,67^2,79^2,139^2,223^2]
    | 4 => [8,9,7,13,31^2]
    | 5 => [8,9,7,13]
    | 6 => [8,9,49]
    | 7 => [9,16]
    | _ => [27]
  let S := (bad r).toFinset
  have pos : ∀d∈S,0<d := by rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have cop : ∀a∈S,∀b∈S,a≠b → a.Coprime b := by rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have limit := avoid_divisors_density S pos cop
  have tests (M : ℕ) : (0 < M ∧ ∀ n : ℕ,
      ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]) ↔ ∀d∈S,¬d∣M := by
    by_cases hM : 0<M
    · rw [and_iff_right hM]
      by_cases small : r≤6
      · have h := universal_modulus_three_six lo small hM
        rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl <;> simpa only [S,bad,List.mem_toFinset] using h
      · have h := universal_modulus_seven_eight (r:=r) (by omega) hM
        rcases (show r=7 ∨ r=8 by omega) with rfl|rfl <;> simpa [S,bad] using h
    · have neutral : M=0 := by omega
      subst M
      have nonempty : S.Nonempty := by
        rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      obtain ⟨d,hd⟩ := nonempty
      constructor
      · rintro ⟨h,_⟩; omega
      · intro h; exact (h d hd (dvd_zero d)).elim
  simp_rw [tests]
  convert limit using 2
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [S,bad,Finset.prod_insert]

/-- Positive integers carrying a square divisor d² with d>K occupy at most
1/K of any initial interval, even before restricting d to be prime. -/
theorem large_square_divisor_bound {K : ℕ} (pos : 0<K) (N : ℕ) :
    ((((range N).filter fun n => 0<n ∧ ∃ d : ℕ,K<d ∧ d^2∣n).card:ℝ)/N) ≤ 1/K := by
  classical
  let D (j : ℕ) := (K+j+1)^2
  let A (j : ℕ) := (range (N/D j)).image (fun t => D j*(t+1))
  have cover : ((range N).filter fun n => 0<n ∧ ∃d : ℕ,K<d ∧ d^2∣n) ⊆ (range N).biUnion A := by
    intro n hn
    obtain ⟨lt,hpos,d,big,dvd⟩ := mem_filter.mp hn
    have ltN := mem_range.mp lt
    have sq := Nat.le_of_dvd hpos dvd
    have le := Nat.le_pow (a:=d) (by decide : 0<2)
    let j := d-(K+1)
    have ej : K+j+1=d := by dsimp [j]; omega
    have dv : D j∣n := by simpa [D,ej] using dvd
    have dpos : 0<D j := by dsimp [D]; positivity
    have tpos := (Nat.le_div_iff_mul_le dpos).mpr (show 1*D j≤n by simpa [D,ej] using sq)
    have tle : n/D j ≤ N/D j := Nat.div_le_div_right (Nat.le_of_lt ltN)
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by dsimp [j]; omega),?_⟩
    apply mem_image.mpr
    refine ⟨n/(D j)-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel tpos,Nat.mul_div_cancel' dv]
  have card : ((range N).filter fun n => 0<n ∧ ∃d : ℕ,K<d ∧ d^2∣n).card ≤
      ∑j∈range N,N/D j := by
    refine (card_le_card cover).trans ((card_biUnion_le ..).trans ?_)
    exact sum_le_sum fun j _ => card_image_le.trans_eq (card_range _)
  have series (t : ℕ) : (∑j∈range t,(1:ℝ)/(D j:ℕ)) ≤ 1/K-1/((K:ℝ)+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have positive : (0:ℝ)<(K:ℝ)+t := by positivity
      have lt : (1:ℝ)/((K:ℝ)+t+1)^2 ≤ 1/((K:ℝ)+t)-1/((K:ℝ)+t+1) := by
        field_simp; nlinarith only [positive]
      have step : 1/(D t:ℝ)≤1/((K:ℝ)+t)-1/((K:ℝ)+t+1) := by
        simpa only [D,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using lt
      rw [←add_assoc]
      linarith only [ih,step]
  have castCard : (((range N).filter fun n => 0<n ∧ ∃d : ℕ,K<d ∧ d^2∣n).card:ℝ) ≤
      ∑j∈range N,((N/D j : ℕ):ℝ) := by exact_mod_cast card
  have lim : (∑j∈range N,((N/D j : ℕ):ℝ)) ≤ (N:ℝ)/K := by
    calc
      _ ≤ ∑j∈range N,(N:ℝ)*(1/(D j:ℕ)) := by
        apply sum_le_sum; intro j _; rw [mul_one_div]
        exact Nat.cast_div_le
      _ = _ := (mul_sum ..).symm
      _ ≤ (N:ℝ)*(1/K) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := series N
        linarith [show (0:ℝ)≤1/((K:ℝ)+N) by positivity]
      _ = _ := mul_one_div ..
  by_cases z : N=0
  · simp [z]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero z)).mpr
    simpa only [one_div_mul_eq_div] using castCard.trans lim

/-- Decreasing finite sieves determine the limiting density when all excess comes
from positive multiples of squares above the cutoff. The truncation error is at most `1/K`. -/
theorem density_of_square_truncations (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) (δ : ℕ → ℝ)
    (contains : ∀ K n, P n → Q K n)
    (decreasing : ∀ K L, K ≤ L → ∀ n, Q L n → Q K n)
    (excess : ∀ K n, 0 < K → Q K n → ¬ P n → 0 < n ∧ ∃ d : ℕ, K < d ∧ d^2 ∣ n)
    (finite_density : ∀ K, Tendsto (fun N : ℕ => (((range N).filter (Q K)).card : ℝ)/N)
      atTop (𝓝 (δ K)))
    (tail_bound : ∀ K : ℕ, 0 < K → ∀ N : ℕ,
      ((((range N).filter fun n => 0<n ∧ ∃ d : ℕ, K<d ∧ d^2 ∣ n).card : ℝ)/N) ≤ 1/K) :
    Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ)/N) atTop (𝓝 (⨅ K, δ K)) ∧
    ∀ K : ℕ, 0 < K → 0 ≤ δ K - (⨅ L, δ L) ∧ δ K - (⨅ L, δ L) ≤ 1/K := by
  classical
  let freq (S : ℕ → Prop) (N : ℕ) : ℝ := (((range N).filter S).card : ℝ)/N
  have monoFreq {S T : ℕ → Prop} (incl : ∀ n, S n → T n) (N : ℕ) : freq S N ≤ freq T N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have sub : (range N).filter S ⊆ (range N).filter T := by
      intro n hn
      obtain ⟨mem, h⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem,incl n h⟩
    exact_mod_cast card_le_card sub
  have lower (K N : ℕ) : freq P N ≤ freq (Q K) N := monoFreq (contains K) N
  have upper (K : ℕ) (hK : 0<K) (N : ℕ) : freq (Q K) N ≤ freq P N + 1/K := by
    let E := (range N).filter fun n => 0<n ∧ ∃ d : ℕ, K<d ∧ d^2 ∣ n
    have incl : (range N).filter (Q K) ⊆ (range N).filter P ∪ E := by
      intro n hn
      obtain ⟨lt,valid⟩ := mem_filter.mp hn
      by_cases h : P n
      · exact mem_union_left _ (mem_filter.mpr ⟨lt,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨lt,excess K n hK valid h⟩)
    have card := (card_le_card incl).trans (card_union_le _ _)
    calc
      _ ≤ ((((range N).filter P).card : ℝ) + (E.card : ℝ))/N := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast card
      _ = freq P N + E.card/N := by rw [add_div]
      _ ≤ _ := add_le_add_right (tail_bound K hK N) _
  have anti : Antitone δ := fun K L le =>
    le_of_tendsto_of_tendsto' (finite_density L) (finite_density K) (monoFreq (decreasing K L le))
  have bdd : BddBelow (Set.range δ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K,rfl⟩
    exact ge_of_tendsto' (finite_density K) fun N => by positivity
  let a := ⨅ L, δ L
  have le (K : ℕ) : a ≤ δ K := ciInf_le bdd K
  have bound (K : ℕ) (pos : 0<K) : δ K - a ≤ 1/K := by
    have lo : δ K - 1/K ≤ a := le_ciInf fun L => by
      have h : δ K ≤ δ L + 1/K := le_of_tendsto_of_tendsto' (finite_density K)
        ((finite_density L).add_const (1/(K:ℝ))) fun N =>
          (upper K pos N).trans (add_le_add_left (lower L N) _)
      linarith
    linarith
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, fun K pos => ⟨sub_nonneg.mpr (le K), bound K pos⟩⟩
  · intro b hb
    have vanish : Tendsto (fun K : ℕ => a-1/(K:ℝ)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨K,pos,cut⟩ := ((eventually_gt_atTop (0:ℕ)).and ((tendsto_order.mp vanish).1 b hb)).exists
    change b < a-1/(K:ℝ) at cut
    have h : b+1/(K:ℝ) < δ K := by linarith [le K]
    filter_upwards [(tendsto_order.mp (finite_density K)).1 _ h] with N large
    change b+1/(K:ℝ) < freq (Q K) N at large
    change b < freq P N
    linarith [upper K pos N]
  · intro b hb
    have tends : Tendsto δ atTop (𝓝 a) := tendsto_atTop_ciInf anti bdd
    obtain ⟨K,cut⟩ := ((tendsto_order.mp tends).2 b hb).exists
    filter_upwards [(tendsto_order.mp (finite_density K)).2 b cut] with N h
    exact (lower K N).trans_lt h

/-- The exact density of moduli at which two sixth powers cover every target.
Truncating the prime product at K gives an upper bound with error at most 1/K. -/
theorem binary_universal_modulus_density :
    let E : Finset ℕ := {7,13,19,31,37,43,61,67,73,79,109,139,223}
    let S (K : ℕ) := ({2,3} : Finset ℕ) ∪ E ∪ ((Finset.range (K+1)).filter fun p => p.Prime ∧ p%4=3)
    let q (p : ℕ) := p^(if p∈E then 1 else 2)
    let δ (K : ℕ) : ℝ := ∏p∈S K, ((q p-1:ℕ):ℝ)/(q p)
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun M => 0 < M ∧ ∀ n : ℕ,
      ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]).card:ℝ)/N)
      atTop (𝓝 (⨅K,δ K)) ∧ ∀K : ℕ, 0<K → 0≤δ K-(⨅L,δ L) ∧ δ K-(⨅L,δ L)≤1/K := by
  intro E S q δ
  classical
  let P (M : ℕ) := 0 < M ∧ ∀ n : ℕ, ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
    (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]
  let Q (K M : ℕ) := ∀p∈S K,¬q p∣M
  have inS (K p : ℕ) : p∈S K ↔ p=2 ∨ p=3 ∨ p∈E ∨ p≤K ∧ p.Prime ∧ p%4=3 := by
    simp [S]
  have prime (K p : ℕ) (hp : p∈S K) : p.Prime := by
    rcases (inS K p).mp hp with rfl|rfl|he|h
    · decide
    · decide
    · simp [E] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact h.2.1
  have two : q 2=4 := by decide
  have three : q 3=9 := by decide
  have form (M : ℕ) (hM : 0 < M) : P M ↔ ¬4∣M ∧ ¬9∣M ∧ (∀p∈E,¬p∣M) ∧
      ∀p:ℕ,p.Prime → p%4=3 → ¬p^2∣M := by
    rw [show P M ↔ _ from and_iff_right hM]
    simpa [E] using (universal_modulus_two hM)
  convert! density_of_square_truncations P Q δ ?_ ?_ ?_ ?_ ?_ using 1
  · congr! 8
  · intro K M all p hp
    obtain ⟨h2,h3,hE,hI⟩ := (form M all.1).mp all
    by_cases e : p∈E
    · simpa [q,e] using hE p e
    rcases (inS K p).mp hp with rfl|rfl|he|h
    · simpa only [two] using h2
    · simpa only [three] using h3
    · exact (e he).elim
    · simpa [q,e] using hI p h.2.1 h.2.2
  · intro K L le M test p hp
    apply test p ((inS L p).mpr ?_)
    rcases (inS K p).mp hp with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1.trans le,h.2⟩))
  · intro K M _ test no
    have h2 := test 2 ((inS K 2).mpr (Or.inl rfl))
    have h3 := test 3 ((inS K 3).mpr (Or.inr (Or.inl rfl)))
    rw [two] at h2
    rw [three] at h3
    have hM : 0 < M := Nat.pos_of_ne_zero (by
      intro z
      subst M
      exact h2 (dvd_zero _))
    refine ⟨hM,?_⟩
    by_contra! safe
    apply no
    apply (form M hM).mpr
    have hE (p : ℕ) (mem : p∈E) : ¬p∣M := by
      have check := test p ((inS K p).mpr (Or.inr (Or.inr (Or.inl mem))))
      simpa [q,mem] using check
    refine ⟨h2,h3,hE,?_⟩
    intro p hp inert
    by_cases big : K<p
    · exact safe p big
    by_cases e : p∈E
    · exact fun d => hE p e ((dvd_pow_self p (by decide : 2≠0)).trans d)
    have h := test p ((inS K p).mpr (Or.inr (Or.inr (Or.inr ⟨by omega,hp,inert⟩))))
    simpa [q,e] using h
  · intro K
    let D (i : S K) := (Finset.range (q i.val)).erase 0
    have pos (i : S K) : 0<q i.val := pow_pos (prime K _ i.property).pos _
    have eq (i : S K) (M : ℕ) : M%(q i.val)∈D i ↔ ¬q i.val∣M := by
      simp [D,Nat.mod_lt _ (pos i),Nat.dvd_iff_mod_eq_zero]
    have size (i : S K) : (D i).card=q i.val-1 := by
      dsimp only [D]; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (pos i)),Finset.card_range]
    have res := coprime_periodic_density (fun i : S K => q i.val) pos
      (fun i j diff => Nat.coprime_pow_primes _ _ (prime K _ i.property) (prime K _ j.property)
        (fun e => diff (Subtype.ext e))) D
      (fun _ _ m => Finset.mem_range.mp (Finset.mem_erase.mp m).2)
    dsimp only [δ]
    rw [←Finset.prod_coe_sort (S K) (fun p:ℕ => ((q p-1:ℕ):ℝ)/(q p))]
    simpa only [eq,size,Subtype.forall,Q] using res
  · exact fun _ pos N => large_square_divisor_bound pos N

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The natural density of positive moduli for which two distinct positive sixth powers
cover every residue lies strictly between 41.9% and 42%. -/
theorem binary_universal_modulus_density_bounds :
    ∃ d : ℝ, 419/1000 < d ∧ d < 42/100 ∧
      Tendsto (fun N : ℕ => (((Finset.range N).filter fun M => 0 < M ∧ ∀ n : ℕ,
      ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧ (∀x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ n [MOD M]).card:ℝ)/N)
      atTop (𝓝 d) := by
  let E : Finset ℕ := {7,13,19,31,37,43,61,67,73,79,109,139,223}
  let S (K : ℕ) := ({2,3} : Finset ℕ) ∪ E ∪ ((Finset.range (K+1)).filter fun p => p.Prime ∧ p%4=3)
  let q (p : ℕ) := p^(if p∈E then 1 else 2)
  let δ (K : ℕ) : ℝ := ∏p∈S K, ((q p-1:ℕ):ℝ)/(q p)
  classical
  have inS (K p : ℕ) : p∈S K ↔ p=2 ∨ p=3 ∨ p∈E ∨ p≤K ∧ p.Prime ∧ p%4=3 := by
    simp [S]
  have numeric : 839/2000 < δ 2000 ∧ δ 2000 < 42/100 := by
    let a := ∏p∈S 2000, (q p-1)
    let b := ∏p∈S 2000, q p
    have eq : δ 2000 = (a:ℝ)/b := by simp only [δ,a,b,Nat.cast_prod,Finset.prod_div_distrib]
    let trial (p : ℕ) :=
      decide (2 ≤ p) && (List.range 45).all fun m => decide (2 ≤ m → m < p → ¬m ∣ p)
    have trial_ok (p : ℕ) (hp : p ≤ 2000) : trial p = true ↔ p.Prime := by
      simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      constructor
      · rintro ⟨hp₂, checks⟩
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨hp₂, fun m hm hmp => checks m ?_ hm ?_⟩
        · have hs : p.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
          omega
        · exact lt_of_le_of_lt hmp (Nat.sqrt_lt_self (by omega))
      · intro hp
        exact ⟨hp.two_le, fun m _ hm hmp => Nat.prime_def_lt'.mp hp |>.2 m hm hmp⟩
    let tested := (range 2001).filter fun p =>
      p=2 ∨ p=3 ∨ p∈E ∨ p%4=3 ∧ trial p=true
    have bounded : ∀ p ∈ E, p ≤ 2000 := by decide
    have sieve : S 2000 = tested := by
      ext p
      rw [inS, show p ∈ tested ↔ _ by exact Finset.mem_filter]
      rw [Finset.mem_range]
      constructor
      · rintro (rfl|rfl|he|⟨hle, hprime, hmod⟩)
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
        · exact ⟨by have := bounded p he; omega, Or.inr (Or.inr (Or.inl he))⟩
        · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨hmod, (trial_ok p hle).mpr hprime⟩))⟩
      · rintro ⟨hlt,h⟩
        rcases h with h|h|h|⟨hmod,hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, (trial_ok p (by omega)).mp hp, hmod⟩))
    have exactBounds : 839*b<2000*a ∧ 100*a<42*b := by
      dsimp only [a,b]
      rw [sieve]
      dsimp only [tested,trial,q,E]
      decide +kernel
    have ratio (a b : ℕ) (bounds : 839*b<2000*a ∧ 100*a<42*b) :
        (839:ℝ)/2000 < (a:ℝ)/b ∧ (a:ℝ)/b < 42/100 := by
      obtain ⟨low,high⟩ := bounds
      have pos : 0 < b := by omega
      have low' : 839*(b:ℝ)<2000*a := by exact_mod_cast low
      have high' : 100*(a:ℝ)<42*b := by exact_mod_cast high
      constructor <;> field_simp [show (0:ℝ)<b by exact_mod_cast pos] <;> linarith
    rw [eq]
    exact ratio a b exactBounds
  have gap : 0 ≤ δ 2000 - (⨅ K, δ K) ∧
      δ 2000 - (⨅ K, δ K) ≤ 1 / 2000 :=
    binary_universal_modulus_density.2 2000 (by decide)
  have close (x y : ℝ) (bound : 839/2000 < x ∧ x < 42/100)
      (err : 0 ≤ x-y ∧ x-y ≤ 1/2000) : 419/1000 < y ∧ y < 42/100 := by
    constructor <;> linarith [bound.1,bound.2,err.1,err.2]
  obtain ⟨lo,hi⟩ := close _ _ numeric gap
  exact ⟨⨅ K, δ K, lo, hi, binary_universal_modulus_density.1⟩

/-- Removing the leading common sixth power costs at most the valuation of the
positive target. The remaining e digits determine the unit-count residue modulo m. -/
theorem small_target_precision_of_dvd {p m r n e : ℕ}
    (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))
    (hr : r < m) (hn : 0<n) (he : 0<e) (md : m∣p^e) :
    (∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^(padicValNat p n+e)]) ↔
      ∀ k : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  have hp : p.Prime := by rcases rule with h|h|h <;> cases h <;> decide
  let v := padicValNat p n
  constructor
  · rintro ⟨xs,len,eq⟩
    let s := (xs.map (·^6)).sum
    change s ≡ n [MOD p^(v+e)] at eq
    have stop : ¬p^(v+1)∣s := by
      intro dv
      have dn := (eq.dvd_iff (pow_dvd_pow p (by omega : v+1≤v+e))).mp dv
      have high : v+1≤v := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn.ne').mp dn
      omega
    have every (k : ℕ) : ∃ ys : List ℕ, ys.length=r ∧ (ys.map (·^6)).sum ≡ s [MOD p^k] :=
      ⟨xs,len,Nat.ModEq.refl _⟩
    have criterion := OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt (n:=s) rule hr
    rcases criterion.mp every with zero|⟨j,u,hs,positive,small⟩
    · exact (stop (by rw [zero]; exact dvd_zero _)).elim
    have depth : 6*j ≤ v := by
      by_contra! bad
      exact stop ((pow_dvd_pow p (by omega : v+1≤6*j)).trans (by rw [hs]; exact dvd_mul_right _ _))
    have div : p^(6*j)∣n := (eq.dvd_iff (pow_dvd_pow p (by omega : 6*j≤v+e))).mp
      (by rw [hs]; exact dvd_mul_right _ _)
    let w := n/p^(6*j)
    have nw : p^(6*j)*w=n := Nat.mul_div_cancel' div
    have modsplit : p^(6*j) * p^(v+e-6*j) = p^(v+e) := by
      rw [←pow_add]; congr 1; omega
    have shortened : u ≡ w [MOD p^(v+e-6*j)] := by
      apply Nat.ModEq.mul_left_cancel' (pow_pos hp.pos (6*j)).ne'
      rwa [←hs,nw,modsplit]
    have unit : u%m = w%m := shortened.of_dvd (md.trans (pow_dvd_pow p (by omega : e≤v+e-6*j)))
    apply (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt rule hr).mpr
    exact Or.inr ⟨j,w,nw.symm,unit ▸ positive,unit ▸ small⟩
  · intro every
    exact every _

/-- Three digits beyond the target valuation suffice simultaneously at 2, 3, and 7. -/
theorem small_target_precision {p m r n : ℕ}
    (rule : (p,m)=(2,8) ∨ (p,m)=(3,9) ∨ (p,m)=(7,7))
    (hr : r < m) (hn : 0<n) :
    (∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^(padicValNat p n+3)]) ↔
      ∀ k : ℕ, ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  apply small_target_precision_of_dvd rule hr hn (by decide : 0<3)
  rcases rule with h|h|h <;> cases h <;> decide
/-- For a positive target at a prime coprime to six, precision one beyond its
valuation decides existence at every higher precision, for any number of summands. -/
theorem tame_precision {p r n : ℕ} (hp : p.Prime) (cop : p.Coprime 6) (pos : 0<n)
    (witness : ∃ xs : List ℕ, xs.length=r ∧
      (xs.map (·^6)).sum ≡ n [MOD p^(n.factorization p+1)]) (k : ℕ) :
    ∃ xs : List ℕ, xs.length=r ∧ (xs.map (·^6)).sum ≡ n [MOD p^k] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases deep : 6 ≤ n.factorization p+1
    · let e := n.factorization p+1-6
      have size : n.factorization p+1 = e+6 := by dsimp [e]; omega
      rw [size] at witness
      rcases (prime_block_test hp cop).mp witness with prim | ⟨dvd, rest⟩
      · exact primitive_lifts hp cop prim k
      · have threshold := (hp.pow_dvd_iff_le_factorization pos.ne').mp dvd
        have val : (n/p^6).factorization p = n.factorization p-6 := by
          rw [Nat.factorization_div dvd]
          change n.factorization p-(p^6).factorization p = _
          rw [Nat.factorization_pow_self hp]
        have eq : (n/p^6).factorization p+1=e := by dsimp [e]; omega
        have lt := Nat.div_lt_self pos (one_lt_pow₀ hp.one_lt (by decide : 6≠0))
        have pos' := Nat.div_pos (Nat.le_of_dvd pos dvd) (pow_pos hp.pos 6)
        have lifted := ih (n/p^6) lt pos' (by simpa only [eq] using rest)
        obtain ⟨ys, len, hy⟩ := (prime_block_test (r:=r) (k:=k) (n:=n) hp cop).mpr
          (Or.inr ⟨dvd, lifted⟩)
        exact ⟨ys, len, hy.of_dvd (pow_dvd_pow p (by omega : k≤k+6))⟩
    · obtain ⟨xs, len, step⟩ := witness
      have hit : ∃ x ∈ xs, ¬p∣x := by
        by_contra! all
        have div : p^(n.factorization p+1) ∣ (xs.map (·^6)).sum := by
          apply List.dvd_sum
          intro y hy
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
          exact (pow_dvd_pow p (by omega : n.factorization p+1≤6)).trans
            (pow_dvd_pow_of_dvd (all x hx) 6)
        have bad := (hp.pow_dvd_iff_le_factorization pos.ne').mp ((step.dvd_iff (dvd_refl _)).mp div)
        omega
      obtain ⟨x, mem, unit⟩ := hit
      obtain ⟨left, right, parts⟩ := List.append_of_mem mem
      subst xs
      apply primitive_lifts hp cop _ k
      refine ⟨x,unit,left++right,by simpa [Nat.add_assoc] using len,?_⟩
      have first := step.of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))
      simpa only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using first
private theorem binary_tame_coprime {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro bad
  rcases hp.dvd_mul.mp (show p∣2*3 from bad) with h|h
  · have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  · have := Nat.le_of_dvd (by decide : 0<3) h
    omega

private theorem binary_primitive_field {p n : ℕ} (hp : p.Prime)
    {x y : ZMod p} (hx : x ≠ 0) (sum : x^6+y^6=n) :
    ∃ u : ℕ, ¬p∣u ∧ ∃ xs : List ℕ, xs.length+1=2 ∧
      u^6+(xs.map (·^6)).sum ≡ n [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have unit : ¬p∣x.val := fun dv => hx (by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff ..).mpr dv)
  refine ⟨x.val,unit,[y.val],rfl,?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa using sum

/-- At an inert tame prime a primitive binary sum is nonzero. Consequently
every locally soluble positive target has valuation divisible by six. -/
theorem binary_inert_valuation {p n : ℕ} (hp : p.Prime) (lo : 5≤p) (hn : 0<n)
    (inert : p%4=3) (all : ∀ k : ℕ, ∃ xs : List ℕ, xs.length=2 ∧
      (xs.map (·^6)).sum ≡ n [MOD p^k]) : 6∣n.factorization p := by
  obtain ⟨j,v,e,x,unit,xs,len,eq⟩ := ((all_powers_iff_primitive hp
    (binary_tame_coprime hp lo)).mp all).resolve_left hn.ne'
  have nonzero : ¬p∣v := by
    intro hit
    match xs with
    | [y] =>
      have d := (eq.dvd_iff (dvd_refl _)).mpr hit
      exact unit (inert_coordinate_dvd hp inert (by simpa using d))
    | [] | _::_::_ => simp at len
  have zv : v≠0 := fun z => nonzero (z ▸ dvd_zero _)
  refine ⟨j,?_⟩
  rw [e,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) zv,Finsupp.add_apply,
    Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd nonzero,add_zero]

/-- Outside the thirteen exceptional primes, an odd prime at least five gives
one local condition: if it is 3 modulo 4 its target valuation is a multiple of six. -/
theorem binary_ordinary_target_iff {p n : ℕ} (hp : p.Prime) (lo : 5≤p) (hn : 0<n)
    (ordinary : p∉([7,13,19,31,37,43,61,67,73,79,109,139,223]:List ℕ)) :
    (∀ k : ℕ, ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]) ↔
      (p%4=3 → 6∣n.factorization p) := by
  refine ⟨fun all inert => binary_inert_valuation hp lo hn inert all,?_⟩
  intro gate
  let : Fact p.Prime := ⟨hp⟩
  have regular (v : ℕ) (nz : (v:ZMod p)≠0) :
      ∃ x y : ZMod p,x≠0 ∧ x^6+y^6=v := by
    by_cases small : p≤1297
    · exact binary_small_nonzero hp lo small ordinary nz
    obtain ⟨x,y,hx,_,sum⟩ := SixthGoodPrimes.two_unit_sixths_of_large hp (by omega) nz
    exact ⟨x,y,hx,sum⟩
  apply (all_powers_iff_primitive hp (binary_tame_coprime hp lo)).mpr
  right
  by_cases nz : (n:ZMod p)≠0
  · obtain ⟨x,y,hx,sum⟩ := regular n nz
    exact ⟨0,n,by simp,binary_primitive_field hp hx sum⟩
  by_cases inert : p%4=3
  · obtain ⟨j,e⟩ := gate inert
    let v := n / p^(n.factorization p)
    have nv : (v:ZMod p) ≠ 0 :=
      fun z => Nat.not_dvd_ordCompl hp hn.ne' ((ZMod.natCast_eq_zero_iff ..).mp z)
    obtain ⟨x,y,hx,sum⟩ := regular v nv
    have fac := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    refine ⟨j,v,?_,binary_primitive_field hp hx sum⟩
    change n=p^(n.factorization p)*v at fac
    rwa [← e]
  · obtain ⟨y,sq⟩ := (FiniteField.isSquare_neg_one_iff (F:=ZMod p)).mpr (by simpa using inert)
    refine ⟨0,n,by simp,binary_primitive_field hp (x:=1) (y:=y) one_ne_zero ?_⟩
    rw [not_ne_iff.mp nz,one_pow,show y^6=(y*y)^3 by ring,←sq]
    ring
/-- A fixed positive target requires exceptional prime tests at just one precision.
Every other obstruction is detected by a valuation in its integer factorization. -/
theorem binary_target_criterion {n : ℕ} (hn : 0<n) :
    let E : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
    let S (p k : ℕ) : Prop := ∃ xs : List ℕ, xs.length=2 ∧
      (xs.map (·^6)).sum ≡ n [MOD p^k]
    (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔
      S 2 (n.factorization 2+3) ∧ S 3 (n.factorization 3+2) ∧
      (∀ p∈E, S p (n.factorization p+1)) ∧
      ∀p∈n.primeFactors, 5≤p → p%4=3 → 6∣n.factorization p := by
  intro E S
  rw [all_moduli_iff_prime_powers]
  have es (p : ℕ) (mem : p∈E) : p.Prime := by
    simp [E] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  constructor
  · intro all
    exact ⟨all 2 Nat.prime_two _,all 3 Nat.prime_three _,fun p mem => all p (es p mem) _,
      fun p mem lo inert => binary_inert_valuation (Nat.mem_primeFactors.mp mem).1 lo hn inert
        (all p (Nat.mem_primeFactors.mp mem).1)⟩
  · rintro ⟨two,three,exceptional,ranks⟩ p hp
    by_cases p2 : p=2
    · subst p
      apply (small_target_precision_of_dvd (p:=2) (m:=8) (r:=2) (e:=3) (Or.inl rfl)
        (by decide) hn (by decide) (by decide)).mp
      simpa only [← Nat.factorization_def n Nat.prime_two] using two
    by_cases p3 : p=3
    · subst p
      apply (small_target_precision_of_dvd (p:=3) (m:=9) (r:=2) (e:=2) (Or.inr (Or.inl rfl))
        (by decide) hn (by decide) (by decide)).mp
      simpa only [← Nat.factorization_def n Nat.prime_three] using three
    have lo : 5≤p := by
      have four : p≠4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    by_cases mem : p∈E
    · exact tame_precision hp (binary_tame_coprime hp lo) hn (exceptional p mem)
    apply (binary_ordinary_target_iff hp lo hn mem).mpr
    intro inert
    by_cases occurs : p∣n
    · exact ranks p (Nat.mem_primeFactors.mpr ⟨hp,occurs,hn.ne'⟩) lo inert
    · simp [Nat.factorization_eq_zero_of_not_dvd occurs]

/-- One bounded search decides local solubility at every modulus for a positive
binary target. The test modulus is a fixed constant times the square of the target. -/
theorem binary_target_single_modulus {n : ℕ} (hn : 0<n) :
    let E : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
    let B := 72*E.prod*n^2
    (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ↔
      ∃ x y : Fin B, x.val^6+y.val^6 ≡ n [MOD B] := by
  intro E B
  let C := 72*E.prod
  have cpos : 0<C := by decide
  have pos : 0<B := Nat.mul_pos cpos (pow_pos hn 2)
  constructor
  · intro all
    obtain ⟨xs,len,_,_,eq⟩ := all B pos
    match xs with
    | [x,y] =>
      exact ⟨⟨x%B,Nat.mod_lt _ pos⟩,⟨y%B,Nat.mod_lt _ pos⟩,
        (((Nat.mod_modEq x B).pow 6).add ((Nat.mod_modEq y B).pow 6)).trans (by simpa using eq)⟩
    | [] | [_] | _::_::_::_ => simp_all
  · rintro ⟨x,y,xyeq⟩
    have lift (p e : ℕ) (hv : p^e∣B) : ∃xs : List ℕ, xs.length=2 ∧
        (xs.map (·^6)).sum ≡ n [MOD p^e] :=
      ⟨[x.val,y.val],rfl,by simpa using xyeq.of_dvd hv⟩
    have divisor (p e : ℕ) (extra : p^e∣C*n) : p^(n.factorization p+e)∣B := by
      rw [pow_add]
      have h := Nat.mul_dvd_mul (Nat.ordProj_dvd n p) extra
      convert h using 1
      dsimp [B,C]
      ring
    apply (binary_target_criterion hn).mpr
    refine ⟨lift 2 _ (divisor 2 3 ?_),lift 3 _ (divisor 3 2 ?_),?_,?_⟩
    · exact dvd_mul_of_dvd_left (by decide : 2^3∣C) _
    · exact dvd_mul_of_dvd_left (by decide : 3^2∣C) _
    · intro p mem
      apply lift p _ (divisor p 1 ?_)
      rw [pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (List.dvd_prod mem) 72) _
    · intro p mem lo inert
      obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp mem
      apply binary_inert_valuation hp lo hn inert
      apply tame_precision hp (binary_tame_coprime hp lo) hn
      apply lift p _ (divisor p 1 ?_)
      simpa using (dvd_mul_of_dvd_right dv C)
/-- Every positive modulus admits two distinct positive sixth-power bases whose
sum is congruent to 5042. At the thirteen exceptional primes the displayed pairs
give all required residues. -/
theorem binary_local_5042 : ∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧
    xs.Nodup ∧ (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ 5042 [MOD M] := by
  apply (binary_target_criterion (n:=5042) (by decide)).mpr
  have v2 : (5042:ℕ).factorization 2=1 := by
    rw [show 5042=2*2521 by decide,Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣2521)]
  have v3 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣5042)
  refine ⟨⟨[1,1],rfl,?_⟩,⟨[1,1],rfl,?_⟩,?_,?_⟩
  · rw [v2]
    decide
  · rw [v3]
    decide
  · intro p mem
    have row (p x y : ℕ) (miss : ¬p∣5042) (eq : x^6+y^6 ≡ 5042 [MOD p]) :
        ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ 5042 [MOD p^((5042:ℕ).factorization p+1)] := by
      refine ⟨[x,y],rfl,?_⟩
      simpa [Nat.factorization_eq_zero_of_not_dvd miss] using eq
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row 7 1 1 (by decide) (by decide)
    · exact row 13 2 2 (by decide) (by decide)
    · exact row 19 0 2 (by decide) (by decide)
    · exact row 31 3 4 (by decide) (by decide)
    · exact row 37 5 6 (by decide) (by decide)
    · exact row 43 0 4 (by decide) (by decide)
    · exact row 61 7 11 (by decide) (by decide)
    · exact row 67 3 10 (by decide) (by decide)
    · exact row 73 4 11 (by decide) (by decide)
    · exact row 79 1 2 (by decide) (by decide)
    · exact row 109 9 13 (by decide) (by decide)
    · exact row 139 12 25 (by decide) (by decide)
    · exact row 223 10 10 (by decide) (by decide)
  · intro p mem lo inert
    have hp := (Nat.mem_primeFactors.mp mem).1
    have dv := (Nat.mem_primeFactors.mp mem).2.1
    rcases hp.dvd_mul.mp (show p∣2*2521 from dv) with small|big
    · have := Nat.le_of_dvd (by decide : 0<2) small
      omega
    · have prime : Nat.Prime 2521 := by norm_num
      have eq := (prime.eq_one_or_self_of_dvd p big).resolve_left hp.ne_one
      subst p
      norm_num at inert
/-- A ternary descent: multiplying the target by a sixth power of 3 preserves
binary representability, since a sum of two sixth powers divisible by 3 has
both bases divisible by 3. -/
theorem binary_three_scale_iff (n t : ℕ) :
    (∃ x y : ℕ, x^6+y^6=(3^t)^6*n) ↔ ∃ x y : ℕ, x^6+y^6=n := by
  have cancel (m : ℕ) : (∃ x y : ℕ, x^6+y^6=3^6*m) ↔ ∃ x y : ℕ, x^6+y^6=m := by
    constructor
    · rintro ⟨x,y,eq⟩
      have div : 3∣x^6+y^6 := by rw [eq]; exact (by decide : 3∣3^6).trans (dvd_mul_right _ _)
      have ck : ∀ u v : Fin 3, 3∣u.val^6+v.val^6 → u.val=0 ∧ v.val=0 := by decide
      have congr := ((Nat.mod_modEq x 3).pow 6).add ((Nat.mod_modEq y 3).pow 6)
      obtain ⟨hx,hy⟩ := ck ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩
        ((congr.dvd_iff (dvd_refl _)).mpr div)
      obtain ⟨a, ax⟩ := Nat.dvd_of_mod_eq_zero hx
      obtain ⟨b, by'⟩ := Nat.dvd_of_mod_eq_zero hy
      refine ⟨a,b, Nat.eq_of_mul_eq_mul_left (by decide : 0<3^6) ?_⟩
      simpa only [ax, by', mul_pow, Nat.mul_add] using eq
    · rintro ⟨x,y,eq⟩
      exact ⟨3*x,3*y,by rw [mul_pow,mul_pow,←Nat.mul_add,eq]⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have next : (3^(t+1))^6*n=3^6*((3^t)^6*n) := by
      rw [pow_succ (3:ℕ) t,mul_pow]
      ring
    rw [next]
    exact (cancel _).trans ih

/-- No target in this unbounded family is a sum of two nonnegative sixth powers. -/
theorem binary_gap_5042 (t : ℕ) : ¬ ∃ x y : ℕ, x^6+y^6=(3^t)^6*5042 := by
  intro ex
  obtain ⟨x,y,eq⟩ := (binary_three_scale_iff 5042 t).mp ex
  have small {z : ℕ} (hz : z^6 ≤ 5042) : z<5 := by
    by_contra! large
    have hh := Nat.pow_le_pow_left large 6
    norm_num at hh
    omega
  have table : ∀ i j : Fin 5, i.val^6+j.val^6 ≠ 5042 := by decide
  exact table ⟨x,small (by omega)⟩ ⟨y,small (by omega)⟩ eq

/-- Multiplying all bases by a positive integer preserves distinctness and
positivity and scales the local target by its sixth power. -/
theorem scale_local_lists {c r M n : ℕ} (hc : 0<c)
    (hit : ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs, 0<x) ∧
      (xs.map (·^6)).sum ≡ n [MOD M]) :
    ∃ xs : List ℕ, xs.length=r ∧ xs.Nodup ∧ (∀ x∈xs, 0<x) ∧
      (xs.map (·^6)).sum ≡ c^6*n [MOD M] := by
  obtain ⟨xs,len,distinct,pos,eq⟩ := hit
  refine ⟨xs.map (c*·), by simpa using len,
    distinct.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hc h), ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact Nat.mul_pos hc (pos x hx)
  · simpa only [List.map_map,Function.comp_def,mul_pow,List.sum_map_mul_left] using eq.mul_left (c^6)

theorem gap_5042_unbounded (B : ℕ) : ∃ t : ℕ, B < (3^t)^6*5042 := by
  refine ⟨B, ?_⟩
  calc
    B < 2^B := Nat.lt_two_pow_self
    _ ≤ 3^B := Nat.pow_le_pow_left (by decide) B
    _ ≤ (3^B)^6 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<3^B) (by decide : 1≤6)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by decide)
/-- The integers 5042·3^(6t) are congruent to sums of two distinct positive sixth
powers at every positive modulus, but are never sums of two nonnegative sixth powers. -/
theorem binary_local_integer_gap_family (t : ℕ) :
    let n := (3^t)^6*5042
    (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ∧
    ¬∃ x y : ℕ, x^6+y^6=n := by
  intro n
  exact ⟨fun M pos => scale_local_lists (by positivity : 0<(3:ℕ)^t)
    (binary_local_5042 M pos),binary_gap_5042 t⟩

theorem binary_local_integer_gaps_unbounded (B : ℕ) : ∃ n : ℕ, B<n ∧
    (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ∧
    ¬∃ x y : ℕ, x^6+y^6=n := by
  obtain ⟨t,large⟩ := gap_5042_unbounded B
  exact ⟨_,large,binary_local_integer_gap_family t⟩

private theorem odd_part_of_binary_two {n : ℕ} (hn : 0<n)
    (all : ∀ k : ℕ, ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ n [MOD 2^k]) :
    ∃ s u : ℕ, n=2^s*u ∧ u%4=1 := by
  obtain ⟨j,v,eq,positive,small⟩ := ((OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt
    (n:=n) (p:=2) (m:=8) (r:=2) (Or.inl rfl) (by decide)).mp all).resolve_left hn.ne'
  by_cases h : v%8=1
  · exact ⟨6*j,v,eq,by omega⟩
  · refine ⟨6*j+1,v/2,?_,by omega⟩
    have mul : 2*(v/2)=v := by omega
    rw [pow_succ,mul_assoc,mul]
    exact eq

private theorem factor_three_of_binary {n : ℕ} (hn : 0<n)
    (all : ∀ k : ℕ, ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ n [MOD 3^k]) :
    6∣n.factorization 3 := by
  obtain ⟨j,v,eq,positive,small⟩ := ((OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff_of_lt
    (n:=n) (p:=3) (m:=9) (r:=2) (Or.inr (Or.inl rfl)) (by decide)).mp all).resolve_left hn.ne'
  have unit : ¬3∣v := by omega
  have hv : v≠0 := by omega
  refine ⟨j,?_⟩
  rw [eq,Nat.factorization_mul (by positivity) hv,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three,Nat.factorization_eq_zero_of_not_dvd unit,add_zero]

private theorem no_large_inert_divisor {n s u : ℕ} (hn : 0<n) (split : n=2^s*u)
    (hu : u%4=1) (good : ∀q∈n.primeFactors, q≤n.sqrt → q%4=3 → 6∣n.factorization q)
    {p : ℕ} (hp : p.Prime) (inert : p%4=3) (dv : p∣n) : p≤n.sqrt := by
  by_contra! large
  have p2 : ¬p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have dp : p∣2^s*u := split ▸ dv
  have du : p∣u := (hp.dvd_mul.mp dp).resolve_left (fun h => p2 (hp.dvd_of_dvd_pow h))
  obtain ⟨m,hm⟩ := du
  have small : p*m≤n := by
    rw [split,hm]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have mlt : m<p := by
    have sq := Nat.sqrt_lt.mp large
    by_contra! ge
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left p ge) small)) sq
  have msqrt : m≤n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_right m mlt.le).trans small)
  have m4 : m%4=3 := by rw [hm,Nat.mul_mod,inert] at hu; omega
  have mz : m≠0 := by omega
  have sum : ∃ x y : ℕ, m=x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq q4
    obtain ⟨prime,qm,_⟩ := Nat.mem_primeFactors.mp hq
    have qle : q ≤ m := Nat.le_of_dvd (by omega) qm
    have q2 : ¬q∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
    have qp : ¬q∣p := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    have nd : m∣n := by rw [split,hm]; exact dvd_mul_of_dvd_right (dvd_mul_left m p) _
    obtain ⟨e,he⟩ := good q (Nat.mem_primeFactors.mpr ⟨prime,qm.trans nd,hn.ne'⟩)
      (qle.trans msqrt) q4
    have not2 : ¬q∣2^s := fun h => q2 (prime.dvd_of_dvd_pow h)
    rw [split,hm,Nat.factorization_mul (by positivity) (mul_ne_zero hp.ne_zero mz),
      Nat.factorization_mul hp.ne_zero mz,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qp,Nat.factorization_eq_zero_of_not_dvd not2,
      zero_add,zero_add] at he
    rw [←Nat.factorization_def m prime,he]
    exact ⟨3*e,by omega⟩
  obtain ⟨x,y,xy⟩ := sum
  have sq (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
    have table : ∀ r : Fin 4, r.val^2%4=0 ∨ r.val^2%4=1 := by decide
    simpa only [←Nat.pow_mod] using table ⟨a%4, Nat.mod_lt _ (by decide)⟩
  rw [xy,Nat.add_mod] at m4
  rcases sq x with l|l <;> rcases sq y with r|r <;> omega

/-- Solubility for every modulus up to n times the larger of 223 and the
integer square root of n suffices for solubility at every positive modulus. -/
theorem binary_target_subquadratic_cutoff {n : ℕ} (hn : 0<n) :
    let B := n * max 223 n.sqrt
    let soluble (M : ℕ) : Prop := ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]
    (∀ M : ℕ, 0<M → soluble M) ↔ (∀ M : ℕ, 0<M → M≤B → soluble M) := by
  intro B soluble
  constructor
  · exact fun h M pos _ => h M pos
  intro tested
  let S (p k : ℕ) : Prop := ∃ xs : List ℕ, xs.length=2 ∧ (xs.map (·^6)).sum ≡ n [MOD p^k]
  have get {p e : ℕ} (hp : 0<p) (small : p^e ≤ max 223 n.sqrt) :
      S p (n.factorization p+e) := by
    have lim : p^(n.factorization p+e) ≤ B := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) small
    obtain ⟨xs,len,_,_,cong⟩ := tested _ (pow_pos hp _) lim
    exact ⟨xs,len,cong⟩
  have two : S 2 (n.factorization 2+3) := get (by decide) ((by decide : 2^3≤223).trans (le_max_left ..))
  have three : S 3 (n.factorization 3+2) := get (by decide) ((by decide : 3^2≤223).trans (le_max_left ..))
  have twoA := (small_target_precision_of_dvd (p:=2) (m:=8) (r:=2) (e:=3) (Or.inl rfl)
    (by decide) hn (by decide) (by decide)).mp (by simpa only [← Nat.factorization_def n Nat.prime_two] using two)
  have threeA := (small_target_precision_of_dvd (p:=3) (m:=9) (r:=2) (e:=2) (Or.inr (Or.inl rfl))
    (by decide) hn (by decide) (by decide)).mp (by simpa only [← Nat.factorization_def n Nat.prime_three] using three)
  have screened : ∀ q∈n.primeFactors, q≤n.sqrt → q%4=3 → 6∣n.factorization q := by
    intro q hq small inert
    have prime := (Nat.mem_primeFactors.mp hq).1
    by_cases threeQ : q=3
    · subst q; exact factor_three_of_binary hn threeA
    have lo : 5≤q := by omega
    have cop : q.Coprime 6 := by
      apply prime.coprime_iff_not_dvd.mpr
      intro hit
      rcases prime.dvd_mul.mp (show q∣2*3 from hit) with h|h
      · have := Nat.le_of_dvd (by decide : 0<2) h; omega
      · have := Nat.le_of_dvd (by decide : 0<3) h; omega
    apply binary_inert_valuation prime lo hn inert
    apply tame_precision prime cop hn
    exact get prime.pos (by simpa using small.trans (le_max_right 223 n.sqrt))
  apply (binary_target_criterion hn).mpr
  refine ⟨two,three,?_,?_⟩
  · intro p he
    have limits : ∀q∈([7,13,19,31,37,43,61,67,73,79,109,139,223]:List ℕ), 0<q ∧ q≤223 := by decide
    obtain ⟨pos,le⟩ := limits p he
    exact get pos (by simpa using le.trans (le_max_left 223 n.sqrt))
  · intro p mem _ inert
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨s,u,split,odd⟩ := odd_part_of_binary_two hn twoA
    exact screened p mem (no_large_inert_divisor hn split odd screened prime inert dv) inert

/-- Every fixed multiple of the target misses some binary local obstructions,
even at arbitrarily large squares of primes. One sixth power already suffices
at the proposed test modulus, while the cube of the prime detects failure. -/
theorem binary_linear_modulus_fails {C : ℕ} (pos : 0<C) (L : ℕ) :
    ∃ p>L, p.Prime ∧ p%4=3 ∧ p^2 ≡ 1 [MOD C] ∧ (p^2)^6 ≡ p^2 [MOD C*p^2] ∧
      ¬ ∃ x y : ℕ, x^6+y^6 ≡ p^2 [MOD p^3] := by
  let : NeZero (4*C) := ⟨by positivity⟩
  obtain ⟨p,large,hp,neg⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q:=4*C) (a:=(-1:ZMod (4*C))) (isUnit_one.neg) L
  have plus : p+1 ≡ 0 [MOD 4*C] := (ZMod.natCast_eq_natCast_iff ..).mp (by simp [neg])
  have sm := plus.of_dvd (dvd_mul_right 4 C)
  have inert : p%4=3 := by change (p+1)%4=0 at sm; omega
  have squared : p^2 ≡ 1 [MOD 4*C] := (ZMod.natCast_eq_natCast_iff ..).mp (by simp [neg])
  have unit := squared.of_dvd (dvd_mul_left C 4)
  refine ⟨p,large,hp,inert,unit,?_,?_⟩
  · rw [show (p^2)^6=(p^2)^5*p^2 by ring]
    simpa only [one_pow,one_mul] using (unit.pow 5).mul_right' (p^2)
  · rintro ⟨x,y,h⟩
    have pd : p∣x^6+y^6 := (h.dvd_iff (dvd_pow_self p (by decide : 3≠0))).mpr
      (dvd_pow_self p (by decide : 2≠0))
    have dx := inert_coordinate_dvd hp inert pd
    have dy := inert_coordinate_dvd hp inert (x:=y) (y:=x) (add_comm (x^6) (y^6) ▸ pd)
    have high (z : ℕ) (div : p∣z) : p^3∣z^6 :=
      (pow_dvd_pow p (by decide : 3≤6)).trans (pow_dvd_pow_of_dvd div 6)
    have no := (h.dvd_iff (dvd_refl _)).mp (dvd_add (high x dx) (high y dy))
    exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by decide : 2<3)))
      (Nat.le_of_dvd (pow_pos hp.pos _) no)

/-- For arbitrarily large primes, a binary representation of the prime's
square exists modulo M exactly when its cube does not divide M. In particular
the first obstructing modulus is the target raised to the power 3/2. -/
theorem binary_prime_square_first_obstruction (L : ℕ) :
    ∃ p>L, p.Prime ∧ ∀ M : ℕ, 0<M →
      ((∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧ (∀ x∈xs,0<x) ∧
        (xs.map (·^6)).sum ≡ p^2 [MOD M]) ↔ ¬p^3∣M) := by
  let E : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
  let C := 72*E.prod
  have pos : 0<C := by decide
  obtain ⟨p,large,hp,_,ground,_,miss⟩ := binary_linear_modulus_fails pos (max L C)
  refine ⟨p,(le_max_left L C).trans_lt large,hp,?_⟩
  intro M positive
  constructor
  · rintro ⟨xs,len,_,_,eq⟩ dv
    match xs with
    | [x,y] => exact miss ⟨x,y,by simpa using eq.of_dvd dv⟩
    | [] | [_] | _::_::_::_ => simp_all
  · intro good
    apply (modulus_iff_its_prime_powers positive).mpr
    intro q hq k dv
    by_cases same : q=p
    · subst q
      have small : k≤2 := by
        by_contra! big
        exact good ((pow_dvd_pow p big).trans dv)
      exact ⟨[0,0],rfl,by simpa using (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p small)).symm⟩
    have small (m : ℕ) (rule : (q,m)=(2,8) ∨ (q,m)=(3,9) ∨ (q,m)=(7,7))
        (div : m∣C) (sz : 1 < m) : ∃ xs : List ℕ, xs.length=2 ∧
          (xs.map (·^6)).sum ≡ p^2 [MOD q^k] := by
      apply (OMA.R_oeis_a350430_R1_H2_R1.Local.soluble_all_iff rule (by decide : 2≤6)).mpr _ k
      have h : p^2%m=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt sz] using ground.of_dvd div
      exact Or.inr ⟨0,p^2,by simp,by omega,by omega⟩
    by_cases two : q=2
    · subst q; exact small 8 (Or.inl rfl) (by decide) (by decide)
    by_cases three : q=3
    · subst q; exact small 9 (Or.inr (Or.inl rfl)) (by decide) (by decide)
    have big : 5≤q := by
      have h4 : q≠4 := by rintro rfl; norm_num at hq
      have := hq.two_le
      omega
    by_cases ex : q∈E
    · have divides : q∣C := (List.dvd_prod ex).trans (dvd_mul_left E.prod 72)
      apply primitive_lifts hq (binary_tame_coprime hq big) _ k
      exact ⟨1,hq.not_dvd_one,[0],rfl,by simpa using (ground.of_dvd divides).symm⟩
    · apply (binary_ordinary_target_iff hq big (pow_pos hp.pos _) ex).mpr _ k
      intro _
      have unit : ¬q∣p^2 := fun d => same ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d))
      rw [Nat.factorization_eq_zero_of_not_dvd unit]
      exact dvd_zero 6

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- Below 5042, passing every binary congruence already gives an exact sum
of two nonnegative sixth powers. The finite sieve covers all smaller targets. -/
theorem binary_prefix_local_global {n : ℕ} (lt : n<5042)
    (all : ∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) :
    ∃ x y : ℕ, x^6+y^6=n := by
  let binaryPrefixMasks : List (ℕ × List ℕ × ℕ) := [
    (8,[0,1],7),
    (9,[0,1],7),
    (7,[0,1],7),
    (13,[0,1,12],6151),
    (19,[0,1,7,11],285071),
    (31,[0,1,2,4,8,16],18290559),
    (37,[0,1,10,11,26,27,36],103590108679),
    (43,[0,1,4,11,16,21,35,41],7400404548415),
    (61,[0,1,3,9,20,27,34,41,52,58,60],2233397837322674143),
    (67,[0,1,9,14,15,22,24,25,40,59,62,64],73485186741158543063),
    (73,[0,1,3,8,9,24,27,46,49,64,65,70,72],9442994553723271749631),
    (64,[0,1,9,17,25,33,41,49,57],434041037028460039),
    (512,[0,1,9,17,25,33,41,49,57,64,65,73,81,89,97,105,113,121,129,137,145,153,161,169,177,185,193,201,209,217,225,233,241,249,257,265,273,281,289,297,305,313,321,329,337,345,353,361,369,377,385,393,401,409,417,425,433,441,449,457,465,473,481,489,497,505],315477833645708167048800588193078732411279195778644550064083798675806212472318752395338218780397727710353690780858835596572894651685754055385238395553287),
    (49,[0,1,8,15,22,29,36,43],26596060791559),
    (121,[0,1,3,4,5,9,12,14,15,16,20,23,25,26,27,31,34,36,37,38,42,45,47,48,49,53,56,58,59,60,64,67,69,70,71,75,78,80,81,82,86,89,91,92,93,97,100,102,103,104,108,111,113,114,115,119],2657157283220261725413961158117816319)]
  have cert : binaryPrefixMasks.all (fun row =>
      decide (0<row.1) && (List.range row.1).all (fun x => decide (x^6%row.1 ∈ row.2.1)) &&
      row.2.1.all (fun a => row.2.1.all (fun b => row.2.2.testBit ((a+b)%row.1)))) = true := by
    decide +kernel
  have checked : ∀ n : Fin 5042,
      binaryPrefixMasks.all (fun row => row.2.2.testBit (n.val%row.1)) = true →
      (List.range 5).any (fun x => (List.range 5).any (fun y => decide (x^6+y^6=n.val))) = true := by
    decide +kernel
  have passes : binaryPrefixMasks.all (fun row => row.2.2.testBit (n%row.1)) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨q,values,mask⟩ mem
    have props := List.all_eq_true.mp cert _ mem
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at props
    have own (x : ℕ) : x^6%q ∈ values := by
      have tmp := props.1.2 (x%q) (Nat.mod_lt _ props.1.1)
      simpa only [← Nat.pow_mod] using tmp
    obtain ⟨xs,len,_,_,eq⟩ := all q props.1.1
    match xs with
    | [x,y] =>
      have rep : (x^6+y^6)%q=n%q := by simpa only [List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,Nat.ModEq] using eq
      have ok := props.2 (x^6%q) (own x) (y^6%q) (own y)
      change mask.testBit (n%q)=true
      rwa [←Nat.add_mod,rep] at ok
    | [] | [_] | _::_::_::_ => simp_all
  have witness := checked ⟨n,lt⟩ passes
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq] at witness
  obtain ⟨x,_,y,_,h⟩ := witness
  exact ⟨x,y,h⟩

/-- The first target that passes every two-summand congruence and fails as an
integer sum, even with repeated or zero bases allowed. -/
theorem least_binary_local_integer_failure :
    IsLeast {n : ℕ | (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ∧ ¬∃ x y : ℕ, x^6+y^6=n} 5042 := by
  constructor
  · simpa using binary_local_integer_gap_family 0
  · rintro n ⟨localTests,miss⟩
    exact le_of_not_gt (fun smaller => miss (binary_prefix_local_global smaller localTests))

/-- Twice a prime is never an integer sum of two nonnegative sixth powers. -/
theorem twice_prime_not_two_sixths {p : ℕ} (hp : p.Prime) :
    ¬∃ x y : ℕ, x^6+y^6=2*p := by
  have ordered (x y : ℕ) (le : x≤y) : x^6+y^6≠2*p := by
    intro eq
    have big : 2≤y := by
      by_contra! small
      interval_cases y <;> interval_cases x <;> norm_num at eq <;> have := hp.two_le <;> omega
    let z := y^2-x^2
    have sum : x^2+z=y^2 := Nat.add_sub_of_le (Nat.pow_le_pow_left le 2)
    let a := x^2+y^2
    let b := x^2*y^2+z^2
    have factor : a*b=2*p := by
      rw [←eq,show x^6+y^6=(x^2)^3+(y^2)^3 by ring]
      dsimp only [a,b]
      rw [←sum]
      ring
    have ysq := Nat.pow_le_pow_left big 2
    have a3 : 3≤a := by dsimp only [a]; omega
    have b3 : 3≤b := by
      by_cases zero : x=0
      · subst x; simpa [b,z] using (show 3≤(y^2)^2 by nlinarith [ysq])
      · have xx : 1≤x^2 := Nat.one_le_pow _ _ (by omega)
        have := Nat.mul_le_mul xx ysq
        dsimp only [b]
        omega
    have hit : p∣a*b := factor ▸ dvd_mul_left p 2
    rcases hp.dvd_mul.mp hit with div|div
    · have bound := Nat.le_of_dvd (by omega : 0<a) div
      have := Nat.mul_le_mul bound b3
      nlinarith only [this,factor,hp.two_le]
    · have bound := Nat.le_of_dvd (by omega : 0<b) div
      have := Nat.mul_le_mul a3 bound
      nlinarith only [this,factor,hp.two_le]
  rintro ⟨x,y,eq⟩
  rcases le_total x y with le|le
  · exact ordered x y le eq
  · exact ordered y x le ((Nat.add_comm _ _).trans eq)

/-- Allowing signed bases does not change the obstruction for twice a prime. -/
theorem twice_prime_not_two_integer_sixths {p : ℕ} (hp : p.Prime) :
    ¬ ∃ x y : ℤ, x^6+y^6=2*(p:ℤ) := by
  rintro ⟨x,y,e⟩
  apply twice_prime_not_two_sixths hp
  refine ⟨x.natAbs,y.natAbs,?_⟩
  have evenSix (t : ℤ) : (t.natAbs : ℤ)^6=t^6 := by
    calc
      (t.natAbs : ℤ)^6 = ((t.natAbs : ℤ)^2)^3 := by ring
      _ = (t^2)^3 := by rw [Int.natAbs_pow_two]
      _ = t^6 := by ring
  exact_mod_cast (show (x.natAbs:ℤ)^6+(y.natAbs:ℤ)^6=2*(p:ℤ) by
    simpa only [evenSix] using e)

/-- An entire progression of primes yields squarefree binary local-to-integer
failures. At all exceptional primes the local witnesses are the pair of ones. -/
theorem twice_prime_local_gap {p : ℕ} (hp : p.Prime) :
    let E : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
    p ≡ 1 [MOD 72*E.prod] →
      (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
        (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ 2*p [MOD M]) ∧ ¬∃ x y : ℕ, x^6+y^6=2*p := by
  rintro E cong
  refine ⟨(binary_target_criterion (n:=2*p) (Nat.mul_pos (by decide) hp.pos)).mpr ?_,twice_prime_not_two_sixths hp⟩
  have mod8 := cong.of_dvd (by decide : 8∣72*E.prod)
  have one : p%8=1 := mod8
  have n3 : ¬3∣2*p := by
    have h := cong.of_dvd (by decide : 3∣72*E.prod)
    change p%3=1 at h
    omega
  have v2 : (2*p).factorization 2=1 := by
    rw [Nat.factorization_mul (by decide) hp.ne_zero,Finsupp.add_apply,Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣p),add_zero]
  have w (m : ℕ) (h : p ≡ 1 [MOD m]) : (1:ℕ)^6+1^6 ≡ 2*p [MOD 2*m] := by
    simpa only [one_pow,one_add_one_eq_two,mul_one] using (h.mul_left' 2).symm
  refine ⟨⟨[1,1],rfl,?_⟩,⟨[1,1],rfl,?_⟩,?_,?_⟩
  · rw [v2]; simpa using w 8 mod8
  · rw [Nat.factorization_eq_zero_of_not_dvd n3]
    have h := (cong.of_dvd (by decide : 9∣72*E.prod)).mul_left 2
    simpa using h.symm
  · intro q mem
    have bounds : q.Prime ∧ 5≤q := by
      simp at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨hq,large⟩ := bounds
    have mq := cong.of_dvd ((List.dvd_prod mem).trans (dvd_mul_left E.prod 72))
    have no : ¬q∣2*p := by
      intro div
      rcases hq.dvd_mul.mp div with d|d
      · have := Nat.le_of_dvd (by decide : 0<2) d; omega
      · exact hq.not_dvd_one ((mq.dvd_iff (dvd_refl _)).mp d)
    refine ⟨[1,1],rfl,?_⟩
    simpa [Nat.factorization_eq_zero_of_not_dvd no] using (mq.mul_left 2).symm
  · intro q mem lo inert
    obtain ⟨hq,dv,_⟩ := Nat.mem_primeFactors.mp mem
    rcases hq.dvd_mul.mp dv with d|d
    · have := Nat.le_of_dvd (by decide : 0<2) d; omega
    · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp d
      omega

open scoped Classical in
/-- Even among numbers that are twice a prime, the locally soluble targets
with no integral representation have a divergent reciprocal sum. -/
theorem binary_local_integer_gap_reciprocals :
    ¬ Summable (fun n : ℕ =>
      if Squarefree n ∧ (∃ p : ℕ, p.Prime ∧ n=2*p) ∧
        (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
          (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ∧
        ¬∃ x y : ℕ, x^6+y^6=n then (1:ℝ)/n else 0) := by
  classical
  let E : List ℕ := [7,13,19,31,37,43,61,67,73,79,109,139,223]
  let C := 72*E.prod
  let : NeZero C := ⟨by decide⟩
  let P (n : ℕ) := Squarefree n ∧ (∃ p : ℕ, p.Prime ∧ n=2*p) ∧
    (∀ M : ℕ, 0<M → ∃ xs : List ℕ, xs.length=2 ∧ xs.Nodup ∧
      (∀x∈xs,0<x) ∧ (xs.map (·^6)).sum ≡ n [MOD M]) ∧ ¬∃ x y : ℕ, x^6+y^6=n
  intro h
  change Summable (fun n : ℕ => if P n then (1:ℝ)/n else 0) at h
  have inj : Function.Injective (fun p : ℕ => 2*p) := by
    intro x y eq
    change 2*x=2*y at eq
    omega
  have doubled := (h.comp_injective inj).mul_left (2:ℝ)
  apply two_sixths_prime_reciprocals (1:ZMod C) isUnit_one
  refine Summable.of_nonneg_of_le (fun p => by split <;> positivity) (fun p => ?_) doubled
  change (if p.Prime ∧ (p:ZMod C)=1 then (1:ℝ)/p else 0) ≤
    2*(if P (2*p) then (1:ℝ)/(2*p:ℕ) else 0)
  by_cases good : p.Prime ∧ (p:ZMod C)=1
  · have congr : p ≡ 1 [MOD C] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using good.2)
    have prime_odd : ¬ 2∣p := by
      have h := congr.of_dvd (by decide : 2∣C)
      change p%2=1 at h
      omega
    have sq := (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr prime_odd)).mpr
      ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr Nat.prime_two).1,
        (Nat.squarefree_and_prime_pow_iff_prime.mpr good.1).1⟩
    have fits : P (2*p) := ⟨sq,⟨p,good.1,rfl⟩,twice_prime_local_gap good.1 congr⟩
    simp only [if_pos good,if_pos fits,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    exact le_rfl
  · rw [if_neg good]
    split <;> positivity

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
