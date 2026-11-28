import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! A discrepancy on the cyclic product yields a scalar polynomial patch. A representative window transfers its score back to the prime box. OpenAI mathematics, adapted by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → let s := k-2
  let A := fun (I : Type) (d : ℕ) (x : ℝ) (g : (I → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∀ ε : ℝ, 0 < ε → ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ ∀ p ≥ (2:ℝ),
    let x := (p+2)^C
    ∀ (m : ℕ) [NeZero m], Odd m → (∀ j : ℕ, 1 ≤ j → j < k → IsUnit (j : ZMod m)) →
    exp x ≤ m → ∀ f : ZMod m → ℝ, (∀ u, f u ∈ Icc 0 1) → let α := 𝔼 u, f u
    exp (-p) ≤ α → (∃ χ : AddChar (ZMod m × ZMod m) ℂ, ε < ‖𝔼 z, χ z *
      ((∏ i : Fin k, ((f (z.1+(i.val:ZMod m)*z.2)/α):ℂ))-1)‖) →
    H*α ≤ 1 ∧ ∃ (d : ℕ) (g : (Unit → ℕ) → ℝ), A Unit d x g ∧
        exp (-x) ≤ 𝔼 z : ZMod m, (f z-H*α)*g (fun _ => z.val)

def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
  let A := fun (I : Type) (d : ℕ) (x : ℝ) (g : (I → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∃ D : ℕ, 2 ≤ D ∧ ∀ (n : ℕ) (N : Fin n → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j,N j)],
    Pairwise (fun i j => (N i).Coprime (N j)) → ∀ (x : ℝ), 2 ≤ x → exp (x+100) ≤ (∏ j,N j : ℕ) →
    ∀ (F : (Fin n → ℕ) → ℝ), (∀ t : (j : Fin n) → Fin (N j), |F (fun j => (t j).val)| ≤ 1) →
    ∀ (d : ℕ) (g : (Unit → ℕ) → ℝ), A Unit d x g →
    exp (-x) ≤ (𝔼 z : ZMod (∏ j,N j), F (fun j => z.val % N j)*g (fun _ => z.val)) →
    ∃ (d' : ℕ) (G : (Fin n → ℕ) → ℝ), A (Fin n) d' ((x+2)^D) G ∧
      exp (-((x+2)^D)) ≤ 𝔼 t : (j : Fin n) → Fin (N j), F (fun j => (t j).val)*G (fun j => (t j).val)

lemma modRep {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)] [NeZero (∏ i,N i)]
    (cop : Pairwise fun i j => (N i).Coprime (N j)) (x : ZMod (∏ i,N i)) (j : Fin n) :
    (ZMod.prodEquivPi N cop x j).val = x.val % N j := by
  have h : ZMod.prodEquivPi N cop x j = (x.val : ZMod (N j)) := by
    calc
      _ = ZMod.prodEquivPi N cop (x.val : ZMod (∏ i,N i)) j := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast]; rfl
  rw [h,ZMod.val_natCast]

lemma boxMean {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)] [NeZero (∏ i,N i)]
    (cop : Pairwise fun i j => (N i).Coprime (N j)) (f : (Fin n → ℤ) → ℝ) :
    (𝔼 z : ZMod (∏ i,N i), f (fun j => ((z.val % N j : ℕ):ℤ))) =
    𝔼 z ∈ Fintype.piFinset (fun j => Finset.Ico (0:ℤ) (N j)), f z := by
  classical
  calc
    _ = 𝔼 u : (j : Fin n) → ZMod (N j), f (fun j => ((u j).val:ℤ)) := by
      apply Fintype.expect_equiv (ZMod.prodEquivPi N cop).toEquiv
      intro z
      simp only [RingEquiv.toEquiv_eq_coe,EquivLike.coe_coe,modRep]
    _ = _ := by
      apply Finset.expect_bij (fun u _ j => ((u j).val:ℤ))
      · intro u _
        exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast (u j).val_lt⟩
      · intros; rfl
      · intro u _ v _ h
        funext j
        apply ZMod.val_injective
        exact_mod_cast congrFun h j
      · intro z hz
        have h j := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz j)
        refine ⟨fun j => (z j:ZMod (N j)),Finset.mem_univ _,?_⟩
        funext j
        rw [ZMod.val_intCast,Int.emod_eq_of_lt (h j).1 (h j).2]

lemma compareMeans {I : Type} (u v : Fintype I) (f g : I → ℝ) (h : ∀ i, f i ≤ g i) :
    (𝔼 i ∈ @Finset.univ I u, f i) ≤ (𝔼 i ∈ @Finset.univ I v, g i) := by
  cases Subsingleton.elim u v
  exact Finset.expect_le_expect fun i _ => h i

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro inv pull k hk s n Q ε hε
  obtain ⟨A,H,hA,hH,invert⟩ := inv k hk ε hε
  obtain ⟨D,hD,transfer⟩ := pull s (by dsimp [s]; omega)
  let t := max A (64*k+100)
  let C := (t+1)*(D+1)
  have ht : A ≤ t := le_max_left _ _
  have ht' : 64*k+100 ≤ t := le_max_right _ _
  have htC : t+1 ≤ C := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨C,H,by omega,hH,?_⟩
  intro p hp a ha x N _ prime inj _ big f B α hf hm gap
  letI : ∀ j, NeZero (N j) := fun j => ⟨(prime j).ne_zero⟩
  have hn : 0 < n := by dsimp [n,s]; positivity
  let i0 : Fin n := ⟨0,hn⟩
  let m := ∏ j,N j
  have hprod (j : Fin n) : N j ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  let cop : Pairwise (fun i j => (N i).Coprime (N j)) := fun i j ne =>
    (prime i).coprime_iff_not_dvd.mpr fun h => ne (inj ((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp h))
  let b := p+2
  let y := b^A
  let v := b^t
  have hb : 4 ≤ b := by dsimp [b]; linarith
  have hy : 2 ≤ y := by
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ b) (by omega : 1 ≤ A)
    simpa only [pow_one] using (show 2 ≤ b^1 from by simpa using (show 2 ≤ b by linarith)).trans hh
  have hyv : y ≤ v := pow_le_pow_right₀ (by linarith) ht
  have htv : (t:ℝ) ≤ v := by
    exact (show (t:ℝ) ≤ (2:ℝ)^t by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hvs : 2*v ≤ b^(t+1) := by
    rw [pow_succ]; change 2*v ≤ v*b
    nlinarith [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ b-2 by linarith)]
  have hmono : b^(t+1) ≤ b^C := pow_le_pow_right₀ (by linarith) htC
  have hcx : b^C ≤ x := pow_le_pow_right₀ (by linarith) (Nat.le_succ C)
  have h100 : (100:ℝ) ≤ v := (show (100:ℝ) ≤ t by exact_mod_cast (show 100 ≤ t by omega)).trans htv
  have hpad : y+100 ≤ x := by linarith
  have hcost : (y+2)^D ≤ b^C := by
    have he : (t+1)*D ≤ C := Nat.mul_le_mul_left _ (Nat.le_succ D)
    exact (pow_le_pow_left₀ (by linarith) (by linarith : y+2 ≤ b^(t+1)) D).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) he)
  have hsize (j) : 64*k ≤ N j := by
    have htk : ((64*k:ℕ):ℝ) ≤ t := by exact_mod_cast (show 64*k ≤ t by omega)
    exact_mod_cast (show ((64*k:ℕ):ℝ) ≤ N j from htk.trans (htv.trans ((show v ≤ x by linarith).trans ((by linarith [add_one_le_exp x] : x ≤ exp x).trans (big j)))))
  have unit' (j : ℕ) (hj : 1 ≤ j) (hj' : j < k) : IsUnit (j:ZMod m) := by
    apply (ZMod.isUnit_iff_coprime j m).mpr
    apply Nat.Coprime.prod_right
    intro i _
    exact ((prime i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hsize i; omega))).symm
  have odd : Odd m := Nat.coprime_two_left.mp ((ZMod.isUnit_iff_coprime 2 m).mp (unit' 2 (by omega) (by omega)))
  have hlarge : exp x ≤ (m:ℝ) := (big i0).trans (by exact_mod_cast hprod i0)
  let f' (u : ZMod m) := f fun j => ((u.val % N j:ℕ):ℤ)
  have havg : (𝔼 u,f' u)=α := boxMean N cop f
  have hB (u : (j:Fin n) → Fin (N j)) : (fun j => ((u j).val:ℤ)) ∈ B :=
    Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast (u j).isLt⟩
  have hf' (u : ZMod m) : f' u ∈ Icc 0 1 :=
    hf _ (hB (fun j => ⟨u.val % N j,Nat.mod_lt _ (prime j).pos⟩))
  have hh := invert p hp m odd unit' ((exp_le_exp.mpr (by linarith : y ≤ x)).trans hlarge) f' hf'
  rw [havg] at hh
  obtain ⟨hHα,d,g,hg,score⟩ := hh (ha.trans hm) (by simpa only [f', Complex.ofReal_div] using gap hsize)
  have hHa : H*a ≤ H*α := mul_le_mul_of_nonneg_left hm (by linarith)
  let F := fun t : Fin n → ℕ => f (fun j => (t j:ℤ))-H*α
  have hF (u : (j:Fin n) → Fin (N j)) : |F (fun j => (u j).val)| ≤ 1 := by
    have h1 := hf _ (hB u)
    have hα : 0 ≤ α := (exp_pos _).le.trans (ha.trans hm)
    dsimp only [F]
    exact abs_le.mpr ⟨by linarith [h1.1],by nlinarith [h1.2, mul_nonneg (by linarith : 0 ≤ H) hα]⟩
  obtain ⟨d',G,hG,hsc⟩ := transfer n N cop y hy ((exp_le_exp.mpr hpad).trans hlarge) F hF d g hg score
  obtain ⟨w,P,φ,L,hmono',hw,hP,hφ,supp,lip,cost,eval⟩ := hG
  have hL : 0 ≤ log (2+(L:ℝ)) := log_nonneg (by linarith [L.coe_nonneg])
  have hx0 : 0 ≤ x := by linarith
  refine ⟨1,d',N,fun _ => 0,w,P,φ,L,by decide,by simp,?_,Nat.le_floor (by linarith),hmono',hw,hP,hφ,supp,lip,?_,?_⟩
  · intro i; exact (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) (Nat.cast_nonneg _)).trans_eq (one_mul _)
  · have hl := Real.log_le_log (by positivity : 0 < 1+(L:ℝ)) (by linarith : 1+(L:ℝ) ≤ 2+L)
    linarith
  · simp only [zero_add,one_mul]
    apply (exp_le_exp.mpr (neg_le_neg (hcost.trans hcx))).trans (hsc.trans ?_)
    apply compareMeans
    intro u
    rw [eval]
    dsimp only [F]
    apply mul_le_mul_of_nonneg_right (sub_le_sub_left hHa _) (tsum_nonneg (fun z => (hφ _).1))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
