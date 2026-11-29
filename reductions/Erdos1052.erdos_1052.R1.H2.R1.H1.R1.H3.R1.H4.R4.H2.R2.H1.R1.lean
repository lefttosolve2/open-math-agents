import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2
import Mathlib

-- Credit: @triptu

/-!
Let n be a unitary perfect number missing 3 and divisible by 25, with
12 ≤ v₂(n). If k counts its repeated odd prime factors, the two least such
primes q,r besides 5 satisfy q < 50(k-1) and r < 3000(k-2). In particular,
when k=3 there are finitely many possible exact supports {5,q,r}.

The sibling reduction by @parton69 already proves that three repeated odd
bases must exist. Here the reciprocal mass outside {5} exceeds 1/50, and
outside any pair {5,q} it exceeds 1/3000. These quantitative estimates
bound the prime values even when further repeated bases occur.

The path decomposition and balance identity are due to @adammcarter. The
reciprocal budget is from @Saevarl. We apply these estimates
to the integers (p+1)/2 at path endpoints. The denominators supported on 2
and 5 up to 50 can be charged exactly, including those giving composite p.
-/

open scoped BigOperators
open Nat

namespace OMA.FiveCore

private theorem smooth_sum {A U : Finset ℕ} (pr : ∀ p ∈ A, p.Prime)
    (support : ∀ t ∈ U, t ∈ factoredNumbers A) :
    ∑ t ∈ U, (t:ℝ)⁻¹ ≤ ∏ p ∈ A, (1-(p:ℝ)⁻¹)⁻¹ := by
  classical
  let f : ℕ →* ℝ := {
    toFun := fun t ↦ (t:ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun a b ↦ by simp [mul_comm] }
  have small {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have series := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) (fun hp ↦ small hp) A).2
  let lift (x : ↥U) : factoredNumbers A := ⟨x.val, support x.val x.property⟩
  have inj : Function.Injective lift := fun _ _ h ↦ Subtype.ext (congrArg (fun z : factoredNumbers A ↦ z.val) h)
  have bound := series.summable.sum_le_tsum (U.attach.image lift)
    (fun (x : factoredNumbers A) _ ↦ (show 0 ≤ f x.val by change 0 ≤ (x.val:ℝ)⁻¹; positivity))
  rw [Finset.sum_image inj.injOn, series.tsum_eq] at bound
  rw [← Finset.sum_attach U (fun t : ℕ ↦ (t:ℝ)⁻¹)]
  simpa only [Finset.filter_true_of_mem pr, f, lift, MonoidHom.coe_mk, OneHom.coe_mk] using bound

private theorem finite_sieve {A T C G : Finset ℕ} {E V : ℚ}
    (pr : ∀ p ∈ A, p.Prime) (support : ∀ t ∈ T, t ∈ factoredNumbers A)
    (cs : ∀ t ∈ C, t ∈ factoredNumbers A) (sub : T ∩ C ⊆ G)
    (tp : ∀ t ∈ T, 1 < t) (gp : ∀ t ∈ G, 1 < t)
    (budget : ∏ p ∈ A, (1-(p:ℝ)⁻¹)⁻¹ ≤ (E:ℝ))
    (cert : let tail := E - ∑ t ∈ C, (t:ℚ)⁻¹
            tail < 1 ∧ ∏ t ∈ G, (1-(t:ℚ)⁻¹)⁻¹ ≤ V*(1-tail)) :
    ∏ t ∈ T, (1-(t:ℝ)⁻¹)⁻¹ ≤ (V:ℝ) := by
  classical
  let D := T \ C
  let tail : ℝ := (E:ℝ) - ∑ t ∈ C, (t:ℝ)⁻¹
  have small : tail < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr cert.1
    push_cast at h
    exact h
  have cut : ∏ t ∈ G, (1-(t:ℝ)⁻¹)⁻¹ ≤ (V:ℝ)*(1-tail) := by
    have h := (Rat.cast_le (K := ℝ)).mpr cert.2
    push_cast at h
    exact h
  have bound := smooth_sum (U := D ∪ C) pr (fun t ht ↦ by
    rcases Finset.mem_union.mp ht with hd | hc
    · exact support t (Finset.mem_sdiff.mp hd).1
    · exact cs t hc)
  have dis : Disjoint D C := Finset.disjoint_left.mpr (fun _ h ↦ (Finset.mem_sdiff.mp h).2)
  rw [Finset.sum_union dis] at bound
  have cap : ∑ t ∈ D, (t:ℝ)⁻¹ ≤ tail := (le_sub_iff_add_le).mpr (bound.trans budget)
  have unit (t : ℕ) (ht : t ∈ T) : (t:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (tp t ht).le)
  have tr := OMA.SourceMass.inverse_budget D (fun t : ℕ ↦ (t:ℝ)⁻¹)
    (fun t ht ↦ ⟨by positivity,unit t (Finset.mem_sdiff.mp ht).1⟩) (cap.trans_lt small)
  have tv : (1-∑ t ∈ D, (t:ℝ)⁻¹)⁻¹ ≤ (1-tail)⁻¹ :=
    inv_anti₀ (sub_pos.mpr small) (sub_le_sub_left cap 1)
  have good := Finset.prod_le_prod_of_subset_of_one_le (f := fun t : ℕ ↦ (1-(t:ℝ)⁻¹)⁻¹) sub
    (fun t ht ↦ inv_nonneg.mpr (sub_nonneg.mpr (unit t (Finset.mem_inter.mp ht).1)))
    (fun t ht _ ↦ (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast gp t ht)))).mpr
      (sub_le_self _ (by positivity)))
  have split : (T ∩ C) ∪ D = T := by
    ext x
    simp only [D,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have sep : Disjoint (T ∩ C) D := Finset.disjoint_left.mpr (fun _ ht hd ↦
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_inter.mp ht).2)
  calc
    _ = (∏ t ∈ T ∩ C, (1-(t:ℝ)⁻¹)⁻¹) * ∏ t ∈ D, (1-(t:ℝ)⁻¹)⁻¹ := by
      rw [← Finset.prod_union sep,split]
    _ ≤ (∏ t ∈ G, (1-(t:ℝ)⁻¹)⁻¹) * (1-tail)⁻¹ :=
      mul_le_mul good (tr.trans tv)
        (Finset.prod_nonneg fun t ht ↦ inv_nonneg.mpr (sub_nonneg.mpr (unit t (Finset.mem_sdiff.mp ht).1)))
        (Finset.prod_nonneg fun t ht ↦ inv_nonneg.mpr (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ (by exact_mod_cast (gp t ht).le))))
    _ ≤ _ := by rw [←div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr small)]; exact cut

set_option maxHeartbeats 2000000 in
private theorem label_product {S T : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime) (two : 2 ∉ S) (five : 5 ∈ S)
    (small : ∑ p ∈ S.erase 5, (p:ℝ)⁻¹ ≤ 1/50)
    (support : ∀ t ∈ T, t ∈ factoredNumbers (insert 2 S))
    (ends : ∀ t ∈ T, 1 < t ∧ (2*t-1).Prime ∧ 2*t-1 ≠ 3) :
    ∏ t ∈ T, (1-(t:ℝ)⁻¹)⁻¹ ≤ 200704000/105595893 := by
  classical
  let C : Finset ℕ := {1,2,4,5,8,10,16,20,25,32,40,50}
  let G : Finset ℕ := {4,10,16,40}
  have finite_support : ∀ t ∈ C, t ∣ 800 := by decide
  have cs (t : ℕ) (ht : t ∈ C) : t ∈ factoredNumbers (insert 2 S) := by
    apply Nat.mem_factoredNumbers_of_dvd _ (finite_support t ht)
    have one : (1:ℕ) ∈ factoredNumbers ∅ := by simp
    have sm : (800:ℕ) ∈ factoredNumbers ({2,5} : Finset ℕ) :=
      Nat.pow_mul_mem_factoredNumbers Nat.prime_two 5
        (Nat.pow_mul_mem_factoredNumbers (by decide : Nat.Prime 5) 2 one)
    exact Nat.factoredNumbers_mono (by simp [five,Finset.insert_subset_iff]) sm
  have au : ∀ p ∈ insert 2 S, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hs
    · exact Nat.prime_two
    · exact pr _ hs
  have eps (p : ℕ) (hp : p ∈ S.erase 5) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1 := by
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (pr p (Finset.mem_of_mem_erase hp)).one_lt.le)⟩
  have eb := OMA.SourceMass.inverse_budget _ _ eps (lt_of_le_of_lt small (by norm_num))
  have ec : (1 - ∑ p ∈ S.erase 5, (p:ℝ)⁻¹)⁻¹ ≤ (1-(1/50:ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have se : insert 5 (S.erase 5) = S := Finset.insert_erase five
  have ebig : ∏ p ∈ insert 2 S, (1-(p:ℝ)⁻¹)⁻¹ ≤ 125/49 := by
    rw [Finset.prod_insert two, ← se, Finset.prod_insert (Finset.notMem_erase 5 S)]
    rw [show (1-((2:ℕ):ℝ)⁻¹)⁻¹=2 by norm_num,show (1-((5:ℕ):ℝ)⁻¹)⁻¹=5/4 by norm_num]
    norm_num at ec
    linarith only [eb.trans ec]
  have classify : ∀ t ∈ C, (2*t-1).Prime → 2*t-1 ≠ 3 → t ∈ G := by decide
  have sub : T ∩ C ⊆ G := fun t ht ↦ classify t (Finset.mem_inter.mp ht).2
    (ends t (Finset.mem_inter.mp ht).1).2.1 (ends t (Finset.mem_inter.mp ht).1).2.2
  have gp : ∀ t ∈ G, 1 < t := by decide
  have cert : let tail : ℚ := 125/49 - ∑ t ∈ C, (t:ℚ)⁻¹
              tail < 1 ∧ ∏ t ∈ G, (1-(t:ℚ)⁻¹)⁻¹ ≤ (200704000/105595893)* (1-tail) := by
    decide +kernel
  have e : ∏ p ∈ insert 2 S, (1-(p:ℝ)⁻¹)⁻¹ ≤ ((125/49 : ℚ):ℝ) := by
    push_cast
    exact ebig
  have result := finite_sieve au support cs sub (fun t ht ↦ (ends t ht).1) gp e cert
  push_cast at result
  exact result

private theorem path_product {S L : Finset ℕ} {V : ℝ}
    (lp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ S)
    (source : ∀ p ∈ L, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S)
    (labels : ∀ T : Finset ℕ, (∀ t ∈ T, t ∈ factoredNumbers (insert 2 S)) →
      (∀ t ∈ T, 1 < t ∧ (2*t-1).Prime ∧ 2*t-1 ≠ 3 ∧ 2*t-1 ∉ S) →
      ∏ t ∈ T, (1-(t:ℝ)⁻¹)⁻¹ ≤ V) :
    ∏ p ∈ L, (((p:ℝ)+1)/(p-1)) ≤ V := by
  let t (p : ℕ) := (p+1)/2
  have eqn (p : ℕ) (hp : p ∈ L) : 2*t p = p+1 := by
    have odd := Nat.odd_iff.mp ((lp p hp).1.odd_of_ne_two (lp p hp).2.1)
    dsimp [t]; omega
  have size (p : ℕ) (hp : p ∈ L) : 1 < t p := by
    have := (lp p hp).1.two_le
    have := eqn p hp
    omega
  let T := L.image t
  have sup (u : ℕ) (hu : u ∈ T) : u ∈ factoredNumbers (insert 2 S) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    refine Nat.mem_factoredNumbers.mpr ⟨by have := size p hp; omega,fun q hq ↦ ?_⟩
    obtain ⟨prime,dvd,-⟩ := Nat.mem_primeFactorsList'.mp hq
    by_cases e : q = 2
    · simp [e]
    · exact Finset.mem_insert_of_mem (source p hp q prime e
        (eqn p hp ▸ dvd.trans (dvd_mul_left _ _)))
  have ends (u : ℕ) (hu : u ∈ T) :
      1 < u ∧ (2*u-1).Prime ∧ 2*u-1 ≠ 3 ∧ 2*u-1 ∉ S := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    simpa [eqn p hp] using And.intro (size p hp) ⟨(lp p hp).1,(lp p hp).2.2⟩
  have inj : Set.InjOn t (L : Set ℕ) := by
    intro x hx y hy e
    have := eqn x hx
    have := eqn y hy
    omega
  have bound := labels T sup ends
  dsimp [T] at bound
  rw [Finset.prod_image inj] at bound
  apply le_trans (le_of_eq (Finset.prod_congr rfl (fun p hp ↦ ?_))) bound
  have ep : (2:ℝ)*(t p:ℝ) = (p:ℝ)+1 := by exact_mod_cast eqn p hp
  have tp : (1:ℝ) < t p := by exact_mod_cast size p hp
  have pp : (1:ℝ) < p := by exact_mod_cast (lp p hp).1.one_lt
  have hu : 1-(t p:ℝ)⁻¹ = ((t p:ℝ)-1)/t p := by field_simp
  rw [hu,inv_div,div_eq_div_iff (ne_of_gt (sub_pos.mpr pp)) (ne_of_gt (sub_pos.mpr tp))]
  nlinarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen kernel_balance two_dvd_of_isUnitaryPerfect one_add_le_B)

set_option maxHeartbeats 1500000 in
private theorem abundance_bound {n : ℕ} {S : Finset ℕ} {R V : ℝ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (binary : 12 ≤ padicValNat 2 n)
    (core : ∏ p ∈ S, (1+((p:ℝ)^n.factorization p)⁻¹) ≤ R)
    (labels : ∀ T : Finset ℕ, (∀ t ∈ T, t ∈ factoredNumbers (insert 2 S)) →
      (∀ t ∈ T, 1 < t ∧ (2*t-1).Prime ∧ 2*t-1 ≠ 3 ∧ 2*t-1 ∉ S) →
      ∏ t ∈ T, (1-(t:ℝ)⁻¹)⁻¹ ≤ V) :
    2 ≤ (1+1/(2:ℝ)^12)*R*V := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p ↦ p ∉ S)
  let K := ∏ p ∈ S, p^n.factorization p
  let K' := ∏ p ∈ S, (1+p^n.factorization p)
  let beta := fun p : ℕ ↦ ((p:ℚ)+1)/(p-1)
  have prime (p : ℕ) (hp : p ∈ S) := ((spec p).mp hp).1
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨mem,-⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase mem), Finset.ne_of_mem_erase mem⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (out : p ∉ S) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have lt : ¬ 2 ≤ n.factorization p := fun e ↦ out ((spec p).mpr
      ⟨pr,p2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩)
    omega
  have eqS : (n.primeFactors.erase 2).filter (fun p ↦ p ∈ S) = S := by
    ext p
    refine ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,fun hp ↦ ?_⟩
    obtain ⟨pr,p2,dvd⟩ := (spec p).mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans dvd,h.2.ne'⟩⟩,hp⟩
  have bal := kernel_balance (N := S) h (two_dvd_of_isUnitaryPerfect h) simple
  rw [eqS] at bal
  have ks (c : ℕ) (hc : c.Prime) (hd : c ∣ K) : c ∈ S := by
    obtain ⟨p,hp,dvd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc (prime p hp)).mp (hc.dvd_of_dvd_pow dvd)]
  have pos : 0 < K := Finset.prod_pos fun p hp ↦ pow_pos (prime p hp).pos _
  obtain ⟨L,sub,source,bound⟩ := master_gen (P := P) (K' := K') pp ks pos bal beta
    (fun p hp ↦ ⟨one_add_le_B (pp p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ ne ↦ (ne rfl).elim)
  have leaves := path_product (S := S) (L := L) (fun p hp ↦
    ⟨(pp p (sub hp)).1,(pp p (sub hp)).2,fun e ↦ absent (e ▸ Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp (sub hp)).1)),(Finset.mem_filter.mp (sub hp)).2⟩) source labels
  have ratio : (K':ℝ)/K = ∏ p ∈ S, (1+((p:ℝ)^n.factorization p)⁻¹) := by
    dsimp [K,K']; push_cast; rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (0:ℝ)<p := by exact_mod_cast (prime p hp).pos
    field_simp; ring
  rw [←Nat.factorization_def n Nat.prime_two] at binary
  have a := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^12)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) binary)
  have realBound := (Rat.cast_le (K := ℝ)).mpr bound
  dsimp [beta] at realBound
  push_cast at realBound
  have aa : 1+1/(2:ℝ)^n.factorization 2 ≤ 1+1/(2:ℝ)^12 := by linarith only [a]
  have hR := (show (0:ℝ) ≤ (K':ℝ)/K by positivity).trans (ratio.le.trans core)
  have both := mul_le_mul aa (ratio.le.trans core)
    (by positivity : 0 ≤ (K':ℝ)/K) (by positivity)
  have final := mul_le_mul both leaves (Finset.prod_nonneg (fun p hp ↦
    div_nonneg (by positivity) (by have hpr := (pp p (sub hp)).1.one_lt
                                   exact sub_nonneg.mpr (by exact_mod_cast hpr.le))))
    (by positivity)
  exact realBound.trans final

theorem mass_away_from_five {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (five : 5 ∈ S) (binary : 12 ≤ padicValNat 2 n) :
    1/50 < ∑ p ∈ S.erase 5, (p:ℝ)⁻¹ := by
  classical
  by_contra! small
  have prime (p : ℕ) (hp : p ∈ S) := ((spec p).mp hp).1
  have two : 2 ∉ S := fun ht ↦ ((spec 2).mp ht).2.1 rfl
  have factor (p : ℕ) (hp : p ∈ S) : 2 ≤ n.factorization p :=
    ((prime p hp).pow_dvd_iff_le_factorization h.2.ne').mp ((spec p).mp hp).2.2
  let H := ∑ p ∈ S, (p:ℝ)⁻¹
  have hm : H = (5:ℝ)⁻¹ + ∑ p ∈ S.erase 5, (p:ℝ)⁻¹ :=
    (Finset.add_sum_erase S (fun p : ℕ ↦ (p:ℝ)⁻¹) five).symm
  have hu : H ≤ 11/50 := by rw [hm]; linarith
  have h0 : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
  have powers := OMA.SourceMass.repeated_power_product prime factor (H := H) rfl
    (hu.trans_lt (by norm_num))
  have ku : (1-H^2)⁻¹ ≤ (1-(11/50:ℝ)^2)⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_left ((sq_le_sq₀ h0 (by norm_num)).mpr hu) 1)
  have bad := abundance_bound h absent spec binary (powers.trans ku)
    (fun T support ends ↦ label_product prime two five small support fun t ht ↦
      ⟨(ends t ht).1,(ends t ht).2.1,(ends t ht).2.2.1⟩)
  norm_num at bad

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem small_pair_certificate {q : ℕ} (hq : q.Prime) (lo : 7 ≤ q) (hi : q < 50) :
    ∃ C G : Finset ℕ,
      (∀ t ∈ C, t ∣ 2^10 * 5^5 * q^3) ∧
      (∀ t ∈ C, (2*t-1).Prime → 2*t-1 ≠ 3 → 2*t-1 ≠ q → t ∈ G) ∧
      (∀ t ∈ G, 1 < t) ∧
      (let tail : ℚ := (5/2) * (q/(q-1:ℚ)) * (3000/2999) - ∑ t ∈ C, (t:ℚ)⁻¹
       tail < 1 ∧ ∏ t ∈ G, (1-(t:ℚ)⁻¹)⁻¹ ≤ 15/8*(1-tail)) := by
  have classify : ∀ i ∈ Finset.range 50, 7 ≤ i → i.Prime → i ∈ ({7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) := by decide +kernel
  have mem := classify q (Finset.mem_range.mpr hi) lo hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{1,2,4,5,7,8,10,14,16,20,25,28,32,35,40,49,50}, {7,10,16,40,49}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,11,16,20,22,25,32,40,44,50,55,64,80,88,100,110,121,125,128,160,176,200,220,242,250,256,275,320,352,400,440,484,500}, {4,10,16,22,40,55,64,100,121,220,250,484}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,13,16,20,25,26,32,40,50,52,64,65,80,100,104,125,128}, {4,10,16,40,52,64,100}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,17,20,25,32,34,40,50,64,68,80,85,100,125,128}, {4,10,16,34,40,64,100}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,19,20,25,32,38,40}, {4,16,19,40}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,23,25,32,40,46,50,64,80}, {4,10,16,40,64}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,29,32,40,50,58}, {4,10,16,40}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,31,32,40,50}, {4,10,31,40}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,32,37,40,50,64,74,80,100}, {4,10,16,37,40,64,100}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,32,40,41,50}, {4,10,16,40}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,32,40,43,50}, {4,10,16,40}, by decide +kernel⟩
  · exact ⟨{1,2,4,5,8,10,16,20,25,32,40,47,50}, {4,10,16,40}, by decide +kernel⟩

private theorem pair_labels {S T : Finset ℕ} {q : ℕ}
    (pr : ∀ p ∈ S, p.Prime) (two : 2 ∉ S) (five : 5 ∈ S)
    (qm : q ∈ S.erase 5) (lo : 7 ≤ q) (hi : q < 50)
    (small : ∑ p ∈ (S.erase 5).erase q, (p:ℝ)⁻¹ ≤ 1/3000)
    (support : ∀ t ∈ T, t ∈ factoredNumbers (insert 2 S))
    (ends : ∀ t ∈ T, 1 < t ∧ (2*t-1).Prime ∧ 2*t-1 ≠ 3 ∧ 2*t-1 ∉ S) :
    ∏ t ∈ T, (1-(t:ℝ)⁻¹)⁻¹ ≤ 15/8 := by
  classical
  let B := (S.erase 5).erase q
  have qs := Finset.mem_of_mem_erase qm
  have qp := pr q qs
  obtain ⟨C,G,dc,tests,gp,cert⟩ := small_pair_certificate qp lo hi
  have cs (t : ℕ) (ht : t ∈ C) : t ∈ factoredNumbers (insert 2 S) := by
    apply Nat.mem_factoredNumbers_of_dvd _ (dc t ht)
    have one : (1:ℕ) ∈ factoredNumbers ∅ := by simp
    have sm := Nat.pow_mul_mem_factoredNumbers Nat.prime_two 10
      (Nat.pow_mul_mem_factoredNumbers (by decide : Nat.Prime 5) 5 (Nat.pow_mul_mem_factoredNumbers qp 3 one))
    apply Nat.factoredNumbers_mono (s := ({2,5,q}:Finset ℕ))
      (by simp [five,qs,Finset.insert_subset_iff])
    simpa only [Finset.insert_empty,mul_one,mul_assoc] using sm
  have sub : T ∩ C ⊆ G := by
    intro t ht
    obtain ⟨inT,inC⟩ := Finset.mem_inter.mp ht
    exact tests t inC (ends t inT).2.1 (ends t inT).2.2.1
      (fun eq ↦ (ends t inT).2.2.2 (eq ▸ qs))
  have au (p : ℕ) (hp : p ∈ insert 2 S) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hs
    · exact Nat.prime_two
    · exact pr _ hs
  have eps (p : ℕ) (hp : p ∈ B) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1 := by
    have hp' := pr p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hp'.one_lt.le)⟩
  have eb := OMA.SourceMass.inverse_budget B (fun p : ℕ ↦ (p:ℝ)⁻¹) eps (lt_of_le_of_lt small (by norm_num))
  have ec : (1-∑ p ∈ B, (p:ℝ)⁻¹)⁻¹ ≤ (1-(1/3000:ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_left small 1)
  have eb' : ∏ p ∈ B, (1-(p:ℝ)⁻¹)⁻¹ ≤ (3000/2999:ℝ) := by
    norm_num at ec
    exact eb.trans ec
  have qpos : (1:ℝ) < q := by exact_mod_cast qp.one_lt
  have eqi : (1-(q:ℝ)⁻¹)⁻¹ = (q:ℝ)/(q-1) := by
    rw [show 1-(q:ℝ)⁻¹ = ((q:ℝ)-1)/q by field_simp,inv_div]
  let E : ℚ := (5/2)*(q/(q-1:ℚ))*(3000/2999)
  have e : ∏ p ∈ insert 2 S, (1-(p:ℝ)⁻¹)⁻¹ ≤ (E:ℝ) := by
    dsimp [E]
    push_cast
    rw [Finset.prod_insert two,
      ← Finset.mul_prod_erase S (fun p : ℕ ↦ (1-(p:ℝ)⁻¹)⁻¹) five,
      ← Finset.mul_prod_erase (S.erase 5) (fun p : ℕ ↦ (1-(p:ℝ)⁻¹)⁻¹) qm]
    rw [show (1-((2:ℕ):ℝ)⁻¹)⁻¹=2 by norm_num,show (1-((5:ℕ):ℝ)⁻¹)⁻¹=5/4 by norm_num,eqi]
    have mul := mul_le_mul_of_nonneg_left eb'
      (show 0 ≤ (5/2:ℝ)*((q:ℝ)/(q-1)) from mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith)))
    dsimp [B] at mul
    linarith only [mul]
  have result := finite_sieve au support cs sub (fun t ht ↦ (ends t ht).1) gp e cert
  push_cast at result
  exact result

private theorem small_pair_mass {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (five : 5 ∈ S) (qm : q ∈ S.erase 5) (lo : 7 ≤ q) (hi : q < 50) (binary : 12 ≤ padicValNat 2 n) :
    1/3000 < ∑ p ∈ (S.erase 5).erase q, (p:ℝ)⁻¹ := by
  classical
  by_contra! small
  have prime (p : ℕ) (hp : p ∈ S) := ((spec p).mp hp).1
  have two : 2 ∉ S := fun ht ↦ ((spec 2).mp ht).2.1 rfl
  have factor (p : ℕ) (hp : p ∈ S) : 2 ≤ n.factorization p :=
    ((prime p hp).pow_dvd_iff_le_factorization h.2.ne').mp ((spec p).mp hp).2.2
  let H := ∑ p ∈ S.erase 5, (p:ℝ)⁻¹
  have qinv := inv_anti₀ (by norm_num : (0:ℝ)<7) (by exact_mod_cast lo : (7:ℝ)≤q)
  have hm : (q:ℝ)⁻¹ + ∑ p ∈ (S.erase 5).erase q, (p:ℝ)⁻¹ = H :=
    Finset.add_sum_erase (S.erase 5) (fun p : ℕ ↦ (p:ℝ)⁻¹) qm
  have hu : H ≤ 1/7+1/3000 := by linarith only [hm,qinv,small]
  have h0 : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
  have powers := OMA.SourceMass.repeated_power_product (B := S.erase 5)
    (fun p hp ↦ prime p (Finset.mem_of_mem_erase hp)) (fun p hp ↦ factor p (Finset.mem_of_mem_erase hp))
    (H := H) rfl (hu.trans_lt (by norm_num))
  have cap := inv_anti₀ (show (0:ℝ)<1-(1/7+1/3000)^2 by norm_num)
    (sub_le_sub_left ((sq_le_sq₀ h0 (by norm_num)).mpr hu) 1)
  have fiveFactor : 1+((5:ℝ)^n.factorization 5)⁻¹ ≤ 26/25 := by
    have e := inv_anti₀ (by norm_num : (0:ℝ)<5^2)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (factor 5 five))
    linarith
  have core : ∏ p ∈ S, (1+((p:ℝ)^n.factorization p)⁻¹) ≤ 17/16 := by
    rw [←Finset.mul_prod_erase S (fun p : ℕ ↦ 1+((p:ℝ)^n.factorization p)⁻¹) five]
    have m := mul_le_mul fiveFactor (powers.trans cap)
      (Finset.prod_nonneg (fun (p : ℕ) (_ : p ∈ S.erase 5) ↦ (show 0 ≤ 1+((p:ℝ)^n.factorization p)⁻¹ by positivity)))
      (by norm_num)
    push_cast
    exact m.trans (by norm_num)
  have bad := abundance_bound h absent spec binary core
    (fun T support ends ↦ pair_labels prime two five qm lo hi small support ends)
  norm_num at bad

theorem mass_away_from_pair {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (five : 5 ∈ S) (qm : q ∈ S.erase 5) (binary : 12 ≤ padicValNat 2 n) :
    1/3000 < ∑ p ∈ (S.erase 5).erase q, (p:ℝ)⁻¹ := by
  obtain ⟨ne,qs⟩ := Finset.mem_erase.mp qm
  obtain ⟨qp,q2,qd⟩ := (spec q).mp qs
  by_cases little : q < 50
  · have q3 : q ≠ 3 := fun eq ↦ absent (eq ▸ (dvd_pow_self q (by decide : 2≠0)).trans qd)
    have lo : 7 ≤ q := by
      have below : ∀ x ∈ Finset.range 7, x.Prime → x=2 ∨ x=3 ∨ x=5 := by decide
      by_contra! ltq
      rcases below q (Finset.mem_range.mpr ltq) qp with e | e | e <;> contradiction
    exact small_pair_mass h absent spec five qm lo little binary
  · have neq : q ≠ 50 := fun eq ↦ (by decide : ¬ Nat.Prime 50) (eq ▸ qp)
    have high : (51:ℝ) ≤ q := by exact_mod_cast (by omega : 51 ≤ q)
    have iq := inv_anti₀ (by norm_num : (0:ℝ)<51) high
    have eqn := Finset.add_sum_erase (S.erase 5) (fun p : ℕ ↦ (p:ℝ)⁻¹) qm
    have low := mass_away_from_five h absent spec five binary
    linarith

private theorem min_bound {T : Finset ℕ} (tn : T.Nonempty) {b : ℕ} (bp : 0 < b)
    (pr : ∀ p ∈ T, p.Prime) (low : 1/(b:ℝ) < ∑ p ∈ T, (p:ℝ)⁻¹) :
    T.min' tn < b*T.card := by
  let q := T.min' tn
  have pos : (0:ℝ) < q := by exact_mod_cast (pr q (T.min'_mem tn)).pos
  have sumBound : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ (T.card:ℝ)/q := by
    calc
      _ ≤ ∑ _p ∈ T, (q:ℝ)⁻¹ := Finset.sum_le_sum fun p hp ↦
        inv_anti₀ pos (by exact_mod_cast T.min'_le p hp)
      _ = _ := by simp [div_eq_mul_inv]
  have low' := (lt_div_iff₀ pos).mp (low.trans_le sumBound)
  have eqn : 1/(b:ℝ)*q = (q:ℝ)/b := by ring
  rw [eqn] at low'
  have hq := (div_lt_iff₀ (by exact_mod_cast bp : (0:ℝ)<b)).mp low'
  simpa [q,Nat.mul_comm] using (show q < T.card*b by exact_mod_cast hq)

/-- For each k there are finitely many choices of the two least repeated
odd primes besides 5, regardless of any other prime values or exponents. -/
theorem two_small_bases {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (five : 5 ∈ S) (binary : 12 ≤ padicValNat 2 n) :
    ∃ q r : ℕ, q ∈ S ∧ r ∈ S ∧ q ≠ 5 ∧ r ≠ 5 ∧ q < r ∧
      (∀ p ∈ S, p ≠ 5 → q ≤ p) ∧ (∀ p ∈ S, p ≠ 5 → p ≠ q → r ≤ p) ∧
      q < 50*(S.card-1) ∧ r < 3000*(S.card-2) := by
  classical
  let T := S.erase 5
  have tc : T.card = S.card-1 := Finset.card_erase_of_mem five
  have low : 1/50 < ∑ p ∈ T, (p:ℝ)⁻¹ := mass_away_from_five h absent spec five binary
  have tn : T.Nonempty := by
    by_contra! empty
    rw [empty,Finset.sum_empty] at low
    norm_num at low
  let q := T.min' tn
  have mem : q ∈ T := T.min'_mem tn
  obtain ⟨ne,qs⟩ := Finset.mem_erase.mp mem
  have least : ∀ p ∈ T, q ≤ p := fun p hp ↦ T.min'_le p hp
  have qt : q < 50*T.card := min_bound tn (by decide : 0<50)
    (fun p hp ↦ ((spec p).mp (Finset.mem_of_mem_erase hp)).1) low
  rw [tc] at qt
  let B := T.erase q
  have bc : B.card = S.card-2 := by
    rw [show B.card = T.card-1 from Finset.card_erase_of_mem mem, tc]
    omega
  have rest : 1/3000 < ∑ p ∈ B, (p:ℝ)⁻¹ :=
    mass_away_from_pair h absent spec five mem binary
  have bn : B.Nonempty := by
    by_contra! empty
    rw [empty,Finset.sum_empty] at rest
    norm_num at rest
  let r := B.min' bn
  have rm : r ∈ B := B.min'_mem bn
  obtain ⟨rq,rt⟩ := Finset.mem_erase.mp rm
  obtain ⟨r5,rs⟩ := Finset.mem_erase.mp rt
  have rb : r < 3000*B.card := min_bound bn (by decide : 0<3000)
    (fun p hp ↦ ((spec p).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).1) rest
  rw [bc] at rb
  have qr : q < r := lt_of_le_of_ne (least r rt) (Ne.symm rq)
  exact ⟨q,r,qs,rs,ne,r5,qr,(fun p hp p5 ↦ least p (Finset.mem_erase.mpr ⟨p5,hp⟩)),
    (fun p hp p5 pn ↦ B.min'_le p (Finset.mem_erase.mpr ⟨pn,Finset.mem_erase.mpr ⟨p5,hp⟩⟩)),qt,rb⟩

end OMA.FiveCore

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H1_R1

/-- Bound the number of simple odd primes for each possible exact triple. -/
def H1 : Prop :=
  ∀ q r : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬3 ∣ n →
    (∀ p, p ∈ ({5,q,r} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    q ≠ 5 → r ≠ 5 → q < r → q < 100 → r < 3000 →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A

/-- With at least one further repeated base, fix the repeated-base count and the two least repeated primes besides
5. Only finitely many such pairs occur for each k under these inequalities. -/
def H2 : Prop :=
  ∀ k q r : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    4 ≤ k → S.card = k → 5 ∈ S → q ∈ S → r ∈ S → q ≠ 5 → r ≠ 5 → q < r →
    (∀ p ∈ S, p ≠ 5 → q ≤ p) → (∀ p ∈ S, p ≠ 5 → p ≠ q → r ≤ p) →
    q < 50*(k-1) → r < 3000*(k-2) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2.H1 := by
  classical
  intro triple fixed
  choose F hF using triple
  choose G hG using fixed
  intro k
  refine ⟨∑ i ∈ Finset.range (50*(k-1)), ∑ j ∈ Finset.range (3000*(k-2)), (F i j + G k i j),?_⟩
  intro n S h absent spec many _ count a big hk five
  obtain ⟨q,r,qs,rs,ne,r5,qr,mq,mr,qt,rb⟩ := OMA.FiveCore.two_small_bases h absent spec five (by omega)
  rw [hk] at qt rb
  have inner := Finset.single_le_sum (f := fun j ↦ F q j + G k q j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr rb)
  have outer := Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (3000*(k-2)), (F i j + G k i j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr qt)
  apply le_trans _ (inner.trans outer)
  by_cases three : k = 3
  · have sub : ({5,q,r}:Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,five,qs,rs]
    have eqS : ({5,q,r}:Finset ℕ) = S := Finset.eq_of_subset_of_card_le sub
      (by simp [hk,three,Ne.symm ne,Ne.symm r5,qr.ne])
    exact (hF q r n h absent (fun p ↦ by rw [eqS]; exact spec p) ne r5 qr
      (by simpa [three] using qt) (by simpa [three] using rb) count a big).trans (Nat.le_add_right ..)
  · exact (hG k q r n S h absent spec (by omega) hk five qs rs ne r5 qr
      mq mr qt rb count a big).trans (Nat.le_add_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2_H1_R1
