import OMAStatements.S_mo_77454
import Mathlib

open OMA.S_mo_77454
open Finset
namespace OMA.P_mo_77454

def fibers {n : ℕ} (c : Fin n → Fin 4) (T : Finset (Fin 4)) :=
  univ.filter (fun x => c x ∈ T)

lemma image_fibers {n : ℕ} (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (T : Finset (Fin 4)) : (fibers c T).image c = T := by
  ext y
  simp only [mem_image, fibers, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hc y
    exact ⟨x, hy, rfl⟩

def colorSum (a b d e : Fin 4) : ℤ :=
  (univ.powerset.filter (fun T : Finset (Fin 4) => a ∈ T ∧ b ∈ T ∧ d ∉ T ∧ e ∉ T)).sum
    (fun T => fCurveWeight T.card)

lemma half {n : ℕ} (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (i j k l : Fin n) : keelHalfSum c i j k l = colorSum (c i) (c j) (c k) (c l) := by
  unfold keelHalfSum colorSum
  let A := univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S ∧ j ∈ S ∧ k ∉ S ∧ l ∉ S)
  let B := A.filter (fun S => S = fibers c (S.image c))
  calc
    _ = B.sum (fCurvePairing c) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro S hS hB
      have hn : S ≠ fibers c (S.image c) := by
        intro he; exact hB (mem_filter.mpr ⟨hS, he⟩)
      exact if_neg hn
    _ = _ := by
      apply sum_bij' (fun S _ => S.image c) (fun T _ => fibers c T)
      · intro S hS
        have hs := (mem_filter.mp hS)
        have hm := (mem_filter.mp hs.1).2
        rw [hs.2] at hm
        exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by simpa [fibers] using hm⟩
      · intro T hT
        have hm := (mem_filter.mp hT).2
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, ?_⟩
        · simpa [fibers] using hm
        · rw [image_fibers c hc]
      · intro S hS; exact (mem_filter.mp hS).2.symm
      · intro T hT; exact image_fibers c hc T
      · intro S hS
        exact if_pos (mem_filter.mp hS).2

lemma color_eq : ∀ a b d e : Fin 4, colorSum a b d e = colorSum a d b e := by decide +kernel

def matLin {I J : Type} [Fintype I] (A : I → J → ℤ) : (I → ℤ) →ₗ[ℤ] (J → ℤ) where
  toFun x j := ∑ i, x i * A i j
  map_add' x y := by funext j; simp [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a x := by funext j; simp [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

def ev := matLin intMatrix5

def E (i : Fin 4) : BDiv5 := ⟨(i.castSucc, 4), i.isLt⟩

def basisH (i : Fin 5) : BDiv5 → ℤ :=
  Fin.cases kapranovH5 (fun j => - bdivIndicator j.castSucc 4) i

def recover := matLin basisH

def extractFun (x : BDiv5 → ℤ) : Fin 5 → ℤ :=
  Fin.cases (x (E 0) + x (E 3) + x ⟨(1,2), by decide⟩) (fun i => x (E i))

def extract : (BDiv5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun := extractFun
  map_add' x y := by
    funext i
    induction i using Fin.cases with
    | zero => simp [extractFun, Pi.add_apply]; ring
    | succ j => simp [extractFun, Pi.add_apply]
  map_smul' a x := by
    funext i
    induction i using Fin.cases with
    | zero => simp [extractFun, Pi.smul_apply, smul_eq_mul]; ring
    | succ j => simp [extractFun, Pi.smul_apply, smul_eq_mul]

def coords := extract.comp ev

def residual : (BDiv5 → ℤ) →ₗ[ℤ] (BDiv5 → ℤ) := LinearMap.id - recover.comp coords

def R (p : BDiv5) : BDiv5 → ℤ :=
  if p.val = (0,1) then keelRel5 4 2 0 1
  else if p.val = (0,2) then keelRel5 4 1 0 2
  else if p.val = (0,3) then keelRel5 4 2 0 1 + keelRel5 4 1 3 0
  else if p.val = (1,3) then keelRel5 4 2 3 1
  else if p.val = (2,3) then keelRel5 4 1 3 2
  else 0

lemma rel_mem (a b c d : Fin 5) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    keelRel5 a b c d ∈ keelSubmodule5 :=
  Submodule.subset_span ⟨a,b,c,d,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,rfl⟩

lemma R_mem (p : BDiv5) : R p ∈ keelSubmodule5 := by
  unfold R
  split_ifs <;> first | exact rel_mem _ _ _ _ (by decide) | exact Submodule.add_mem _ (rel_mem _ _ _ _ (by decide)) (rel_mem _ _ _ _ (by decide)) | exact Submodule.zero_mem _

lemma residual_single : ∀ p q : BDiv5, residual (Pi.single p 1) q = R p q := by decide +kernel

lemma recover_single : ∀ i j : Fin 5, coords (recover (Pi.single i 1)) j = (Pi.single i (1 : ℤ) : Fin 5 → ℤ) j := by decide +kernel

lemma rel_zero : ∀ (a b c d : Fin 5) (q : BDiv5),
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → fCurveEval5 (keelRel5 a b c d) q = 0 := by decide +kernel

lemma decompose {I : Type} [Fintype I] [DecidableEq I] (v : I → ℤ) :
    (∑ i, v i • Pi.single i (1 : ℤ)) = v := by
  funext j
  simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

lemma residual_mem (v : BDiv5 → ℤ) : residual v ∈ keelSubmodule5 := by
  rw [← decompose v, map_sum]
  apply Submodule.sum_mem
  intro p _
  rw [map_smul, show residual (Pi.single p 1) = R p from funext (residual_single p)]
  exact Submodule.smul_mem _ _ (R_mem p)

lemma right_inv (v : Fin 5 → ℤ) : coords (recover v) = v := by
  calc
    _ = coords (recover (∑ i, v i • Pi.single i 1)) := by rw [decompose]
    _ = _ := by simp_rw [map_sum, map_smul, show ∀ i : Fin 5, coords (recover (Pi.single i 1)) = Pi.single i 1 from fun i => funext (recover_single i), decompose]

lemma ev_kills : keelSubmodule5 ≤ LinearMap.ker ev := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
  exact LinearMap.mem_ker.mpr (funext (fun q => rel_zero a b c d q ⟨hab,hac,had,hbc,hbd,hcd⟩))

lemma coords_kills : keelSubmodule5 ≤ LinearMap.ker coords := by
  intro v hv
  have h := LinearMap.mem_ker.mp (ev_kills hv)
  exact LinearMap.mem_ker.mpr (by change extract (ev v) = 0; rw [h,map_zero])

lemma inj_coords : Function.Injective (keelSubmodule5.liftQ coords coords_kills) := by
  apply (LinearMap.ker_eq_bot).mp
  apply Submodule.ker_liftQ_eq_bot
  intro v hv
  have h := LinearMap.mem_ker.mp hv
  have hm := residual_mem v
  change v - recover (coords v) ∈ keelSubmodule5 at hm
  simpa [h] using hm

lemma surj_coords : Function.Surjective (keelSubmodule5.liftQ coords coords_kills) := by
  intro v
  exact ⟨Submodule.Quotient.mk (recover v), right_inv v⟩

lemma spec5 : ∀ (p q : BDiv5) (c : Fin 5 → Fin 4), Function.Surjective c →
      c q.val.1 = c q.val.2 → fCurvePairing c ({p.val.1, p.val.2} : Finset (Fin 5)) = intMatrix5 p q := by
  decide +kernel

end OMA.P_mo_77454
open OMA.P_mo_77454

theorem OMA.solution : type_of% @OMA.S_mo_77454.main := by
  refine ⟨?_, ?_, ?_, ?_, spec5⟩
  · intro n c hc i j k l _ _ _ _ _ _
    rw [half c hc, half c hc]; exact color_eq _ _ _ _
  · refine ⟨keelSubmodule5.liftQ ev ev_kills, fun v => rfl, ?_⟩
    intro x y h
    apply inj_coords
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact congrArg extract h
  · refine ⟨LinearEquiv.ofBijective _ ⟨inj_coords, surj_coords⟩, fun v => ⟨rfl, fun i => by simp [coords, extract, extractFun, E, ev, matLin, fCurveEval5]⟩⟩
  · refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro h
    have he := congrArg (keelSubmodule5.liftQ ev ev_kills) h
    have hq := congrFun he (E 0)
    change fCurveEval5 kapranovH5 (E 0) = fCurveEval5 (kapranovH5 + bdivIndicator 0 4) (E 0) at hq
    exact (by decide : ¬ fCurveEval5 kapranovH5 (E 0) = fCurveEval5 (kapranovH5 + bdivIndicator 0 4) (E 0)) hq
