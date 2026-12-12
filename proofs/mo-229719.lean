import OMAStatements.S_mo_229719
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_229719
namespace Proof_S_mo_229719

variable {n : ℕ}

private lemma deltad (I J : Bits n) : delta (delta I J) J = I := by
  funext i
  simp [delta]

private lemma cc (S I : Bits n) : chi S I = chi I S := by
  simp only [chi, and_comm]

private lemma cm (S I J : Bits n) : chi S (delta I J) = chi S I * chi S J := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hS : S i = true <;> by_cases hI : I i = true <;> by_cases hJ : J i = true <;> simp_all [delta]

private lemma cq (S I : Bits n) : chi S I * chi S I = 1 := by
  rw [← cm]
  simp [chi,delta]

private lemma tq (q I J : Bits n) : twist q I J * twist q I J = 1 := by
  unfold twist
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split <;> simp

private lemma count : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

private lemma ortho (I J : Bits n) :
    ∑ K, chi I K * chi K J = if J = I then (2:ℝ)^n else 0 := by
  classical
  by_cases h : J = I
  · subst J
    simp_rw [show ∀ K, chi K I = chi I K from fun K => cc K I, cq]
    simp
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, J i = I i from fun e => h (funext e))
  let b : Bits n := fun j => decide (j = i)
  have hm : chi I b * chi J b = -1 := by
    rw [cc I, cc J, ← cm]
    unfold chi
    rw [Finset.prod_eq_single i]
    · simp only [b,delta,decide_true,true_and]
      cases hI : I i <;> cases hJ : J i <;> simp_all
    · intro j _ hji
      simp [b,hji]
    · simp
  let e : Bits n ≃ Bits n := ⟨fun K => delta K b, fun K => delta K b,
    fun K => deltad K b, fun K => deltad K b⟩
  have he := Equiv.sum_comp e (fun K => chi I K * chi K J)
  have hn (K : Bits n) : chi I (e K) * chi (e K) J = -(chi I K * chi K J) := by
    change chi I (delta K b) * chi (delta K b) J = _
    rw [cc _ J, cm, cm, cc K J]
    calc
      _ = chi I K * chi J K * (chi I b * chi J b) := by ring
      _ = _ := by rw [hm]; ring
  simp_rw [hn,Finset.sum_neg_distrib] at he
  linarith

private noncomputable def W (d : Bits n → Cl n) (I : Bits n) : Cl n :=
  ∑ J, chi I J • d J

private lemma ww (d : Bits n → Cl n) (I : Bits n) : W (W d) I = (2:ℝ)^n • d I := by
  classical
  unfold W
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ortho]
  simp

private lemma wscale (d : Bits n → Cl n) (r : ℝ) (I : Bits n) :
    W (fun J => r • d J) I = r • W d I := by
  unfold W
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun J _ => smul_comm _ _ _

private lemma dr (q : Bits n) (a : Cl n) (J : Bits n) :
    divideBlade q (rightBlade q a J) J = a := by
  funext I
  simp only [divideBlade,rightBlade,deltad,← mul_assoc,tq,one_mul]

private lemma rd (q : Bits n) (a : Cl n) (J : Bits n) :
    rightBlade q (divideBlade q a J) J = a := by
  funext I
  simp only [divideBlade,rightBlade,deltad,← mul_assoc,tq,one_mul]

private noncomputable def back (q : Bits n) (a : Bits n → Cl n) (J : Bits n) : Cl n :=
  rightBlade q (W a J) J

private lemma back_w (q : Bits n) (d : Bits n → Cl n) : back q (wirtinger q d) = d := by
  let b := fun J => divideBlade q (d J) J
  funext I
  change rightBlade q (W (fun J => ((2:ℝ)^n)⁻¹ • W b J) I) I = d I
  rw [wscale,ww,inv_smul_smul₀ (by positivity)]
  exact rd q (d I) I

private lemma w_back (q : Bits n) (a : Bits n → Cl n) : wirtinger q (back q a) = a := by
  funext I
  simp only [wirtinger,back,dr]
  change ((2:ℝ)^n)⁻¹ • W (W a) I = a I
  rw [ww,inv_smul_smul₀ (by positivity)]

private lemma flips (q S : Bits n) (a b : Cl n) :
    flipSign S (flipSign S a) = a ∧
    flipSign S (product q a b) = product q (flipSign S a) (flipSign S b) := by
  constructor
  · funext I
    simp only [flipSign,← mul_assoc,cq,one_mul]
  funext I
  simp only [flipSign,product,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [rightBlade,flipSign,cm]
  calc
    _ = chi S I * (b J * (twist q (delta I J) J * a (delta I J))) *
        (chi S J * chi S J) := by rw [cq,mul_one]
    _ = _ := by ring

private lemma recover (L : Cl n →ₗ[ℝ] Cl n) (h : Cl n) :
    L h = diff (fun J => L (blade J)) h := by
  classical
  have e : ∑ J, h J • blade J = h := by
    funext I
    simp [blade, Finset.sum_apply]
  calc
    _ = L (∑ J, h J • blade J) := congrArg L e.symm
    _ = _ := by simp [diff]

private lemma rebuild (q : Bits n) (a : Bits n → Cl n) (h : Cl n) :
    diff (back q a) h = ∑ S, product q (a S) (flipSign S h) := by
  unfold diff product
  rw [Finset.sum_comm (f := fun S J => flipSign S h J • rightBlade q (a S) J)]
  refine Finset.sum_congr rfl fun J _ => ?_
  funext I
  simp only [back,W,rightBlade,flipSign,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [cc S J]; ring

private lemma expansion (q : Bits n) (d a : Bits n → Cl n) :
    Expansion q d a ↔ a = wirtinger q d := by
  classical
  constructor
  · intro e
    have he : d = back q a := by
      funext I
      have h := (e (blade I)).trans (rebuild q a (blade I)).symm
      simpa [diff,blade] using h
    rw [he,w_back]
  · rintro rfl h
    exact (congrArg (fun b => diff b h) (back_w q d).symm).trans (rebuild q _ h)


private lemma basisProd (q I J : Bits n) :
    product q (blade I) (blade J) = twist q I J • blade (delta I J) := by
  classical
  have e : product q (blade I) (blade J) = rightBlade q (blade I) J := by
    simp [product,blade]
  rw [e]
  funext K
  by_cases h : K = delta I J
  · subst K
    simp [rightBlade,blade,deltad]
  have hk : delta K J ≠ I := fun x => h (by rw [← x,deltad])
  simp [rightBlade,blade,h,hk]

private lemma basisSign (q : Bits n) (i j : Fin n) :
    twist q (bit i) (bit j) = if j < i ∨ j = i ∧ q i = true then -1 else 1 := by
  unfold twist
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp [bit]
    · intro k _ hk
      simp [bit,hk]
    · simp
  · intro k _ hk
    simp [bit,hk]
  · simp

private lemma rel (q : Bits n) : Relations q := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have e : delta (bit i) (bit i) = fun _ => false := by funext k; simp [delta]
    rw [basisProd,basisSign,e]
    simp
  · intro i j hij
    have e : delta (bit i) (bit j) = delta (bit j) (bit i) := by
      funext k
      exact Bool.xor_comm _ _
    rw [basisProd,basisProd,basisSign,basisSign,e]
    rcases lt_or_gt_of_ne hij with lt | gt
    · simp [lt,lt.not_gt,hij.symm]
    · simp [gt,gt.not_gt,hij]
  · intro S i
    have e : chi S (bit i) = if S i = true then -1 else 1 := by
      unfold chi
      rw [Finset.prod_eq_single i]
      · simp [bit]
      · intro j _ hj
        simp [bit,hj]
      · simp
    funext K
    by_cases hk : K = bit i
    · subst K
      simp [flipSign,blade,e]
    · simp [flipSign,blade,hk]

private lemma vanish (q : Bits n) (d : Bits n → Cl n) :
    (∃ b : Cl n, ∀ h, diff d h = product q b h) ↔
      ∀ S : Bits n, S ≠ (fun _ => false) → wirtinger q d S = 0 := by
  classical
  let o : Bits n := fun _ => false
  have ef (h : Cl n) : flipSign o h = h := by funext K; simp [flipSign,o,chi]
  have ep (h : Cl n) : product q 0 h = 0 := by
    funext I
    simp [product,Finset.sum_apply,rightBlade]
  have onlyOne (a : Bits n → Cl n) (ha : ∀ S, S ≠ o → a S = 0) (h : Cl n) :
      ∑ S, product q (a S) (flipSign S h) = product q (a o) h := by
    rw [Finset.sum_eq_single o]
    · rw [ef]
    · intro S _ hS
      rw [ha S hS,ep]
    · simp
  constructor
  · rintro ⟨b,hb⟩ S hS
    let a := fun T => if T = o then b else 0
    have ha : ∀ T, T ≠ o → a T = 0 := by intro T hT; simp [a,hT]
    have eq : Expansion q d a := by
      intro h
      rw [onlyOne a ha,hb]
      simp [a]
    rw [← (expansion q d a).mp eq,ha S hS]
  · intro hw
    exact ⟨wirtinger q d o, fun h =>
      ((expansion q d _).mpr rfl h).trans (onlyOne _ hw h)⟩

private lemma calculus (q : Bits n) : Calculus q := by
  refine ⟨?_, ?_, vanish q⟩
  · intro f x a
    constructor
    · rintro ⟨D,hD,h⟩
      refine ⟨hD.differentiableAt, ?_⟩
      rw [hD.fderiv]
      apply (expansion q _ _).mp
      intro v
      exact (recover D.toLinearMap v).symm.trans (h v)
    · rintro ⟨hf,ha⟩
      refine ⟨_,hf.hasFDerivAt,?_⟩
      intro v
      exact (recover (fderiv ℝ f x).toLinearMap v).trans ((expansion q _ _).mpr ha v)
  · intro a
    let D : Cl n →ₗ[ℝ] Cl n := {
      toFun := diff (back q a)
      map_add' := by intro x y; simp [diff,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [diff,Finset.smul_sum,smul_smul]
    }
    let L : Cl n →L[ℝ] Cl n := D.toContinuousLinearMap
    exact ⟨L, fun x => ⟨L,L.hasFDerivAt,rebuild q a⟩⟩

private lemma classicalPair : OMA.S_mo_229719.Classical := by
  classical
  have e : (Finset.univ : Finset (Bits 1)) =
      {fun _ => false, fun _ => true} := by
    ext J
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    cases h : J 0
    · left
      funext i
      rw [Fin.eq_zero i,h]
    · right
      funext i
      rw [Fin.eq_zero i,h]
  have ne : (fun _ : Fin 1 => false) ≠ fun _ => true := by
    intro h
    have h0 := congrFun h 0
    contradiction
  intro d
  simp [complexValue,wirtinger,divideBlade,e,ne,chi,twist]
  unfold delta
  simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end Proof_S_mo_229719
open Proof_S_mo_229719

theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  refine ⟨?_, classicalPair⟩
  intro n q
  exact ⟨rel q, calculus q, count, flips q, recover,
    ⟨Function.LeftInverse.injective (back_w q), Function.RightInverse.surjective (w_back q)⟩,
    expansion q⟩
