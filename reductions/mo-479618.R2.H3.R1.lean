import OMAReductions.R_mo_479618_R2
import Mathlib

/-!
# Four-site potentials for the randomized Pascal triangle

Source https://mathoverflow.net/questions/479618
Credit @ECqwq

The hypotheses are explicit integer inequalities for five nonnegative parents.
H1 is the endpoint bias 41/200. H2 gives the four remaining coefficients
of the interpolation to bias one. Neither involves a probability space.
Summing the local inequalities cancels the flux. Four-site independence
and a fixed padded cycle then give a geometric bound on expected row mass.
-/

namespace OMA.R_mo_479618_R2_H3_R1

open Finset OMA.S_mo_479618 MeasureTheory ProbabilityTheory
open Fin.NatCast

/-- Endpoint bias, four ordinary 41/200 coins. -/
def H1 : Prop :=
  let data : List (ℕ × ℕ) := [(437,129945),(17,29916),(392,95795),(167,67028),(417,29130),(192,145230),(217,31433),(117,6350),(242,144534),(153,26838),(278,144534),(528,17652),(53,41428),(178,27280),(553,16822),(203,66269),(328,95795),(453,44846),(103,5488),(603,14270),(283,31433),(408,78316),(208,127514),(333,29130),(458,405),(233,66269),(483,42453),(288,145230),(313,129945),(238,27280),(18,18251),(393,44846),(518,53236),(293,67028),(418,405),(118,39153),(243,26838),(523,37284),(423,42453),(73,33887),(154,39153),(279,6350),(454,53236),(229,5488),(479,37284),(384,17652),(139,33887),(389,16822),(239,41428),(399,14270),(174,18251),(299,29916)]
  let features : List (ℕ × ℤ × (Fin 4 → ℤ)) := data.map fun d =>
    (d.2, if d.1=437 then 12173 else if d.1=17 then 130 else if d.1=313 then -12173 else if d.1=299 then -130 else 0, fun i => Int.ofNat (d.1 / 5^i.val % 5)-2)
  let form (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) : ℤ := ∑ i, v i*(z i:ℤ)
  let phi (z : Fin 4 → ℕ) := features.foldr (fun f acc => (f.1:ℤ)*|form f.2.2 z| + acc) 0
  let flux (z : Fin 4 → ℕ) := features.foldr (fun f acc => f.2.1*|form f.2.2 z| + acc) 0
  let k : ℕ := 0
  ∀ x : Fin 5 → ℕ,
    let L := fun i : Fin 4 => x i.castSucc
    let R := fun i : Fin 4 => x i.succ
    let child (s : Fin 4 → Bool) (i : Fin 4) := combine (s i) (L i) (R i)
    let heads (s : Fin 4 → Bool) := (univ.filter (fun i => s i=true)).card
    let den := Int.ofNat (Nat.choose 4 k * 200^(4-k))
    let num (h : ℕ) := Int.ofNat (h.choose k * 41^(h-k) * 159^(4-h))
    10001*(phi L + phi R)*den ≤
      20000*((∑ s : Fin 4 → Bool, num (heads s)*phi (child s))+(flux L-flux R)*den)

/-- The forcing coefficients, averaged over subsets of each fixed positive size. -/
def H2 : Prop :=
  let data : List (ℕ × ℕ) := [(437,129945),(17,29916),(392,95795),(167,67028),(417,29130),(192,145230),(217,31433),(117,6350),(242,144534),(153,26838),(278,144534),(528,17652),(53,41428),(178,27280),(553,16822),(203,66269),(328,95795),(453,44846),(103,5488),(603,14270),(283,31433),(408,78316),(208,127514),(333,29130),(458,405),(233,66269),(483,42453),(288,145230),(313,129945),(238,27280),(18,18251),(393,44846),(518,53236),(293,67028),(418,405),(118,39153),(243,26838),(523,37284),(423,42453),(73,33887),(154,39153),(279,6350),(454,53236),(229,5488),(479,37284),(384,17652),(139,33887),(389,16822),(239,41428),(399,14270),(174,18251),(299,29916)]
  let features : List (ℕ × ℤ × (Fin 4 → ℤ)) := data.map fun d =>
    (d.2, if d.1=437 then 12173 else if d.1=17 then 130 else if d.1=313 then -12173 else if d.1=299 then -130 else 0, fun i => Int.ofNat (d.1 / 5^i.val % 5)-2)
  let form (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) : ℤ := ∑ i, v i*(z i:ℤ)
  let phi (z : Fin 4 → ℕ) := features.foldr (fun f acc => (f.1:ℤ)*|form f.2.2 z| + acc) 0
  let flux (z : Fin 4 → ℕ) := features.foldr (fun f acc => f.2.1*|form f.2.2 z| + acc) 0
  ∀ j : Fin 4,
  let k := j.val+1
  ∀ x : Fin 5 → ℕ,
    let L := fun i : Fin 4 => x i.castSucc
    let R := fun i : Fin 4 => x i.succ
    let child (s : Fin 4 → Bool) (i : Fin 4) := combine (s i) (L i) (R i)
    let heads (s : Fin 4 → Bool) := (univ.filter (fun i => s i=true)).card
    let den := Int.ofNat (Nat.choose 4 k * 200^(4-k))
    let num (h : ℕ) := Int.ofNat (h.choose k * 41^(h-k) * 159^(4-h))
    10001*(phi L + phi R)*den ≤
      20000*((∑ s : Fin 4 → Bool, num (heads s)*phi (child s))+(flux L-flux R)*den)

theorem main : H1 → H2 → OMA.R_mo_479618_R2.H3 := by
  intro low high
  let avg {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
      (f : (ι → Bool) → ℝ) : ℝ :=
    ∑ s : ι → Bool, (∏ i, if s i then p else 1-p)*f s

  have total_weight (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
      (∑ s : ι → Bool, ∏ i, (if s i then p else 1-p))=1 := by
    rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1-p)]
    simp

  have avg_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (p : ℝ)
      (f : κ → (ι → Bool) → ℝ) :
      avg p (fun s => ∑ j, f j s)=∑ j, avg p (f j) := by
    simp only [avg,Finset.mul_sum]
    exact Finset.sum_comm

  have avg_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (p : ℝ) (e : α ≃ β) (f : (α → Bool) → ℝ) :
      avg p (fun s : β → Bool => f (fun i => s (e i)))=avg p f := by
    classical
    let E : (α → Bool) ≃ (β → Bool) := e.arrowCongr (Equiv.refl _)
    unfold avg
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro s _
    have ev (i : α) : E s (e i)=s i := by simp [E]
    change (∏ i, if E s i then p else 1-p)*f (fun i => E s (e i)) = _
    rw [show (fun i => E s (e i))=s from funext ev]
    congr 1
    rw [← e.prod_comp]
    simp only [ev]

  have avg_sum_left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (p : ℝ) (f : (α → Bool) → ℝ) :
      avg p (fun s : α ⊕ β → Bool => f (fun i => s (.inl i)))=avg p f := by
    classical
    unfold avg
    rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    change (∑ v : β → Bool, ((∏ i, if u i then p else 1-p) *
      (∏ j, if v j then p else 1-p))*f u) = _
    calc
      _ = ((∏ i, if u i then p else 1-p)*f u)*(∑ v : β → Bool, ∏ j, if v j then p else 1-p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros;ring
      _ = _ := by rw [total_weight,mul_one]

  have avg_embed {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (p : ℝ) (i : α ↪ β) (f : (α → Bool) → ℝ) :
      avg p (fun s : β → Bool => f (fun j => s (i j)))=avg p f := by
    classical
    let e₀ := Equiv.ofInjective i i.injective
    let U := ↥((Set.range i)ᶜ : Set β)
    let e := (Equiv.sumCongr e₀ (Equiv.refl U)).trans (Equiv.Set.sumCompl (Set.range i))
    have ev (a : α) : e (.inl a)=i a := rfl
    calc
      _ = avg p (fun s : α ⊕ U → Bool => f (fun j => s (.inl j))) := by
        simpa only [ev] using avg_equiv p e (fun s => f (fun j => s (.inl j)))
      _ = avg p f := avg_sum_left p f

  let left4 (x : Fin 5 → ℕ) (i : Fin 4) := x i.castSucc
  let right4 (x : Fin 5 → ℕ) (i : Fin 4) := x i.succ
  let next4 (x : Fin 5 → ℕ) (b : Fin 4 → Bool) (i : Fin 4) :=
    combine (b i) (left4 x i) (right4 x i)

  let LocalLaw (p lam : ℝ) (phi flux : (Fin 4 → ℕ) → ℝ) : Prop :=
    ∀ x : Fin 5 → ℕ, lam/2*(phi (left4 x)+phi (right4 x)) ≤
      avg p (fun b => phi (next4 x b)) + flux (left4 x)-flux (right4 x)

  let window {m : ℕ} [NeZero m] (w : ℕ) (x : Fin m → ℕ) (j : Fin m) (i : Fin w) :=
    x (j+(i.val : Fin m))

  let potential {m : ℕ} [NeZero m] (f : (Fin 4 → ℕ) → ℝ) (x : Fin m → ℕ) :=
    ∑ j : Fin m, f (window 4 x j)

  let cyclicNext {m : ℕ} [NeZero m] (x : Fin m → ℕ) (b : Fin m → Bool) (j : Fin m) :=
    combine (b j) (x (j-1)) (x j)

  have shift_sum {m : ℕ} [NeZero m] (f : Fin m → ℝ) (a : Fin m) :
      (∑ j, f (j+a))=∑ j, f j := Equiv.sum_comp (Equiv.addRight a) f

  have in_window {m : ℕ} [NeZero m] (hm : 4 ≤ m) (j : Fin m) :
      Function.Injective (fun i : Fin 4 => (j+1)+(i.val : Fin m)) := by
    intro a b hab
    have hc := congrArg Fin.val (add_left_cancel hab)
    apply Fin.ext
    change a.val % m = b.val % m at hc
    simpa only [Nat.mod_eq_of_lt (show a.val < m by omega),
      Nat.mod_eq_of_lt (show b.val < m by omega)] using hc

  have local_position {m : ℕ} [NeZero m] (hm : 4 ≤ m)
      (p : ℝ) (phi : (Fin 4 → ℕ) → ℝ) (x : Fin m → ℕ) (j : Fin m) :
      avg p (fun b => phi (window 4 (cyclicNext x b) (j+1))) =
        avg p (fun b => phi (next4 (window 5 x j) b)) := by
    let e : Fin 4 ↪ Fin m := ⟨_,in_window hm j⟩
    have eq (b : Fin m → Bool) :
        window 4 (cyclicNext x b) (j+1) =
          next4 (window 5 x j) (fun i => b (e i)) := by
      funext i
      simp only [window,cyclicNext,next4,left4,right4,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,
        Nat.cast_one]
      change combine (b (j+1+(i.val : Fin m))) _ _ = combine (b (j+1+(i.val : Fin m))) _ _
      congr 2 <;> abel
    simp_rw [eq]
    exact avg_embed p e (fun b => phi (next4 (window 5 x j) b))

  have local_to_cycle {m : ℕ} [NeZero m] (hm : 4 ≤ m) {p lam : ℝ}
      {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux) (x : Fin m → ℕ) :
      lam*potential phi x ≤ avg p (fun b => potential phi (cyclicNext x b)) := by
    have r (j : Fin m) : right4 (window 5 x j)=window 4 x (j+1) := by
      funext i
      simp only [right4,window,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      congr 1;abel
    have l (j : Fin m) : left4 (window 5 x j)=window 4 x j := rfl
    have hj (j : Fin m) := law (window 5 x j)
    simp only [r,l,← local_position hm] at hj
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
    rw [← Finset.mul_sum] at all
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at all
    rw [shift_sum (fun j => phi (window 4 x j)) 1,
        shift_sum (fun j => flux (window 4 x j)) 1,add_sub_cancel_right,
        ← avg_sum] at all
    have step (b : Fin m → Bool) : (∑ j, phi (window 4 (cyclicNext x b) (j+1))) =
        potential phi (cyclicNext x b) := shift_sum (fun j => phi (window 4 (cyclicNext x b) j)) 1
    simp only [step] at all
    change lam*(∑ j, phi (window 4 x j)) ≤ _
    linarith only [all]

  have potential_le {m : ℕ} [NeZero m] (f : (Fin 4 → ℕ) → ℝ) (c : Fin 4 → ℝ)
      (bound : ∀ z, f z ≤ ∑ i, c i*(z i:ℝ)) (x : Fin m → ℕ) :
      potential f x ≤ (∑ i, c i)*∑ j, (x j:ℝ) := by
    calc
      _ ≤ ∑ j, ∑ i, c i*(window 4 x j i:ℝ) := Finset.sum_le_sum (fun j _ => bound _)
      _ = _ := by
        rw [Finset.sum_comm,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum]
        exact congrArg (c i * ·) (shift_sum (fun j => (x j:ℝ)) _)

  let padded (m : ℕ) (l : List ℕ) (j : Fin m) := l.getD j.val 0

  let grow (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) := List.ofFn fun j : Fin (n+2) =>
    if j.val=0 ∨ j.val=n+1 then 1 else combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)

  have pad_step {n q : ℕ} (hn : n+1 ≤ q) (l : List ℕ) (len : l.length=n+1)
      (hl : l.getD 0 0=1) (hr : l.getD n 0=1) (s : Fin (q+1) → Bool) :
      padded (q+1) (grow n l (fun i => s (i.castLE (by omega)))) =
        cyclicNext (padded (q+1) l) s := by
    funext j
    rcases eq_or_ne j 0 with rfl | hne
    · have hlast : (0:Fin (q+1))-1=Fin.last q := by
        apply sub_eq_iff_eq_add.mpr
        exact (Fin.last_add_one q).symm
      simp only [padded,cyclicNext,hlast,Fin.val_last,Fin.val_zero]
      rw [List.getD_eq_default l 0 (by omega : l.length ≤ q),hl]
      change (grow n l _).getD 0 0=_
      simp [grow,List.getD_eq_getElem?_getD,combine,Nat.dist]
    · have hj : j.val ≠ 0 := by simpa using hne
      simp only [cyclicNext,padded,Fin.val_sub_one_of_ne_zero hne]
      by_cases h : j.val < n+2
      · rw [List.getD_eq_getElem _ _ (by simp only [grow,List.length_ofFn]; exact h)]
        simp only [grow,List.getElem_ofFn,Fin.castLE_mk]
        by_cases he : j.val=n+1
        · rw [if_pos (Or.inr he),he,Nat.add_one_sub_one,hr,
            List.getD_eq_default l 0 (by omega : l.length ≤ n+1)]
          cases s j <;> rfl
        · rw [if_neg (not_or_intro hj he)]
      · rw [List.getD_eq_default _ _ (by simp [grow]; omega),
            List.getD_eq_default l 0 (by omega : l.length ≤ j.val-1),
            List.getD_eq_default l 0 (by omega : l.length ≤ j.val)]
        cases s j <;> rfl

  have pad_drift {n q : ℕ} (hq : 4 ≤ q+1) (hn : n+1 ≤ q)
      {p lam : ℝ} {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux)
      (l : List ℕ) (len : l.length=n+1) (hl : l.getD 0 0=1) (hr : l.getD n 0=1) :
      lam*potential phi (padded (q+1) l) ≤
        avg p (fun s => potential phi (padded (q+1) (grow n l s))) := by
    let e : Fin (n+2) ↪ Fin (q+1) := Fin.castLEEmb (by omega)
    rw [← avg_embed p e (fun s => potential phi (padded (q+1) (grow n l s)))]
    simpa only [e,Fin.castLEEmb_apply,pad_step hn l len hl hr] using
      local_to_cycle hq law (padded (q+1) l)

  have padded_mass {m : ℕ} (l : List ℕ) (h : l.length ≤ m) :
      (∑ j : Fin m, (padded m l j : ℝ))=(l.sum : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (∑ j : Fin (l.length+d), (padded _ l j : ℝ)) =
      ∑ j ∈ range (l.length+d), (l.getD j 0 : ℝ) from
        Fin.sum_univ_eq_sum_range (fun j => (l.getD j 0 : ℝ)) _,
      Finset.sum_range_add]
    simp only [List.getD_eq_default l 0 (Nat.le_add_right _ _),Nat.cast_zero,
      Finset.sum_const_zero,add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    have eq : List.ofFn (fun j : Fin l.length => l.getD j.val 0)=l := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_ofFn,List.getD_eq_getElem l 0 hj]
    have hsum := congrArg (List.sum (α:=ℕ)) eq
    rw [Fin.sum_ofFn] at hsum
    exact_mod_cast hsum

  have singleton_potential {q : ℕ} (hq : 4 ≤ q+1)
      (phi : (Fin 4 → ℕ) → ℝ) (c : Fin 4 → ℝ)
      (axis : ∀ z : Fin 4 → ℕ, (∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) →
        phi z=∑ i, c i*(z i:ℝ)) :
      potential phi (padded (q+1) [1])=∑ i, c i := by
    let x := padded (q+1) [1]
    have uniq (j : Fin (q+1)) (a b : Fin 4)
        (ha : window 4 x j a ≠ 0) (hb : window 4 x j b ≠ 0) : a=b := by
      have zero_of (i : Fin 4) (hi : window 4 x j i ≠ 0) : j+(i.val:Fin (q+1))=0 := by
        apply Fin.ext
        by_contra h
        have hn : (j+(i.val:Fin (q+1))).val ≠ 0 := h
        have big : [1].length ≤ (j+(i.val:Fin (q+1))).val :=
          Nat.pos_of_ne_zero hn
        exact hi (List.getD_eq_default [1] 0 big)
      have he := add_left_cancel ((zero_of a ha).trans (zero_of b hb).symm)
      have hv := congrArg Fin.val he
      change a.val % (q+1)=b.val % (q+1) at hv
      apply Fin.ext
      simpa only [Nat.mod_eq_of_lt (show a.val < q+1 by omega),
        Nat.mod_eq_of_lt (show b.val < q+1 by omega)] using hv
    change (∑ j, phi (window 4 x j))=_
    simp_rw [fun j => axis (window 4 x j) (uniq j)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have sm := Equiv.sum_comp (Equiv.addRight (i.val:Fin (q+1))) (fun j => (x j:ℝ))
    change (∑ j, (window 4 x j i:ℝ))=(∑ j, (x j:ℝ)) at sm
    rw [sm,padded_mass [1] (by simp),List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,mul_one]

  have geometric_from_local {p lam : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hlam : 0 ≤ lam)
      {phi flux : (Fin 4 → ℕ) → ℝ} (law : LocalLaw p lam phi flux)
      (c : Fin 4 → ℝ) (hc : 0 < ∑ i, c i)
      (bound : ∀ z : Fin 4 → ℕ, phi z ≤ ∑ i, c i*(z i:ℝ))
      (axis : ∀ z : Fin 4 → ℕ, (∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) →
        phi z=∑ i, c i*(z i:ℝ))
      {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
      (h : ∀ i, μ {ω | C i ω=true}=ENNReal.ofReal p) (N : ℕ) :
      lam^N ≤ ∫ ω, ((row (fun i => C i ω) N).sum:ℝ) ∂μ := by
    let q := N+3
    have hq : 4 ≤ q+1 := by dsimp [q]; omega
    let P (l : List ℕ) := potential phi (padded (q+1) l)
    let R (n : ℕ) (ω : Ω) := row (fun i => C i ω) n
    let V (n : ℕ) := ∫ ω, P (R n ω) ∂μ
    have intP (n : ℕ) : Integrable (fun ω => P (R n ω)) μ := DriftIntegral.integrable_row μ C hm n P
    have step (n : ℕ) (hn : n<N) : lam*V n ≤ V (n+1) := by
      let g (l l' : List ℕ) := P l' - lam*P l
      have hv := PascalDrift.transfer μ p hp hp' C hm hi h n g (by
        intro l len left right _
        have hd := pad_drift hq (show n+1 ≤ q by dsimp [q]; omega) law l len left right
        change 0 ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p)*
          (P (grow n l s)-lam*P l)
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total_weight,one_mul]
        exact sub_nonneg.mpr hd)
      change 0 ≤ ∫ ω, P (R (n+1) ω)-lam*P (R n ω) ∂μ at hv
      rw [integral_sub (intP _) ((intP _).const_mul lam),integral_const_mul] at hv
      exact sub_nonneg.mp hv
    have base : V 0=∑ i, c i := by
      change (∫ _ : Ω, potential phi (padded (q+1) [1]) ∂μ)=_
      simp [singleton_potential hq phi c axis]
    have induction_bound (n : ℕ) (hn : n ≤ N) : (∑ i, c i)*lam^n ≤ V n := by
      induction n with
      | zero => simp [base]
      | succ n ih =>
        rw [pow_succ',← mul_left_comm]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) hlam).trans (step n (by omega))
    have comparison (ω : Ω) : P (R N ω) ≤ (∑ i, c i)*((R N ω).sum:ℝ) := by
      have a := potential_le phi c bound (padded (q+1) (R N ω))
      rw [padded_mass _ (by dsimp [R,q]; rw [DriftBoundary.row_length]; omega)] at a
      exact a
    have upper := integral_mono (intP N)
      ((DriftIntegral.integrable_row μ C hm N (fun l => (l.sum:ℝ))).const_mul (∑ i, c i)) comparison
    rw [integral_const_mul] at upper
    exact (mul_le_mul_iff_right₀ hc).mp ((induction_bound N le_rfl).trans upper)

  let Feature := ℕ × ℤ × (Fin 4 → ℤ)

  let form (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) : ℤ := ∑ i, v i*(z i:ℤ)

  let energy (fs : List Feature) (z : Fin 4 → ℕ) : ℤ := fs.foldr (fun f acc => (f.1:ℤ)*|form f.2.2 z| + acc) 0

  let flow (fs : List Feature) (z : Fin 4 → ℕ) : ℤ := fs.foldr (fun f acc => f.2.1*|form f.2.2 z| + acc) 0

  let budget (fs : List Feature) (i : Fin 4) : ℤ := fs.foldr (fun f acc => (f.1:ℤ)*|f.2.2 i| + acc) 0

  have form_bound (v : Fin 4 → ℤ) (z : Fin 4 → ℕ) :
      |form v z| ≤ ∑ i, |v i| * (z i:ℤ) := by
    simpa only [form,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] using
      Finset.abs_sum_le_sum_abs (fun i => v i*(z i:ℤ)) univ

  have form_axis (v : Fin 4 → ℤ) (z : Fin 4 → ℕ)
      (axis : ∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) :
      |form v z| = ∑ i, |v i| * (z i:ℤ) := by
    by_cases exists_index : ∃ j, z j ≠ 0
    · obtain ⟨j,hj⟩ := exists_index
      have zero (i : Fin 4) (hi : i≠j) : z i=0 := by
        by_contra hn
        exact hi (axis i j hn hj)
      unfold form
      rw [sum_eq_single j (fun i _ hi => by simp [zero i hi]) (by simp),
        sum_eq_single j (fun i _ hi => by simp [zero i hi]) (by simp),abs_mul,
        abs_of_nonneg (Int.natCast_nonneg _)]
    · push Not at exists_index
      simp [form,exists_index]

  have energy_bound_int (fs : List Feature) (z : Fin 4 → ℕ) :
      energy fs z ≤ ∑ i, budget fs i * (z i:ℤ) := by
    induction fs with
    | nil => simp [energy,budget]
    | cons f fs ih =>
      simp only [energy,budget,List.foldr_cons,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (form_bound f.2.2 z) (Int.natCast_nonneg _)) ih

  have energy_axis_int (fs : List Feature) (z : Fin 4 → ℕ)
      (axis : ∀ i j, z i ≠ 0 → z j ≠ 0 → i=j) :
      energy fs z = ∑ i, budget fs i * (z i:ℤ) := by
    induction fs with
    | nil => simp [energy,budget]
    | cons f fs ih =>
      simp only [energy,budget,List.foldr_cons,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
        ih,form_axis f.2.2 z axis]

  let heads (s : Fin 4 → Bool) := (univ.filter (fun i => s i=true)).card

  let numerator (k h : ℕ) : ℕ := h.choose k * 41^(h-k) * 159^(4-h)
  let denominator (k : ℕ) : ℕ := Nat.choose 4 k * 200^(4-k)

  let CoefficientLaw (phi flux : (Fin 4 → ℕ) → ℤ) (k : ℕ) : Prop :=
    ∀ x : Fin 5 → ℕ,
      10001*(phi (left4 x)+phi (right4 x))*(denominator k:ℤ) ≤
      20000*((∑ s : Fin 4 → Bool, (numerator k (heads s):ℤ)*phi (next4 x s))+
        (flux (left4 x)-flux (right4 x))*(denominator k:ℤ))

  have bernstein_weight (a b : ℝ) (h : ℕ) (hh : h ≤ 4) :
      (41*a+b)^h*(159*a)^(4-h) =
      ∑ k : Fin 5, (a^(4-k.val)*b^k.val)*(numerator k.val h:ℝ) := by
    interval_cases h <;> norm_num [Fin.sum_univ_succ,numerator,Nat.choose] <;> ring

  have bernstein_one (a b : ℝ) :
      (200*a+b)^4=∑ k : Fin 5, (a^(4-k.val)*b^k.val)*(denominator k.val:ℝ) := by
    norm_num [Fin.sum_univ_succ,denominator,Nat.choose]
    ring

  have combine_coefficients {phi flux : (Fin 4 → ℕ) → ℤ}
      (coeff : ∀ k : Fin 5, CoefficientLaw phi flux k.val)
      {p : ℝ} (hp : 41/200 ≤ p) (hp' : p ≤ 1) :
      LocalLaw p (10001/10000) (fun z => (phi z:ℝ)) (fun z => (flux z:ℝ)) := by
    let a := (1-p)/159
    let b := (200*p-41)/159
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : 200*a+b=1 := by dsimp [a,b]; ring
    let t (k : Fin 5) := a^(4-k.val)*b^k.val
    have total : (∑ k, t k*(denominator k.val:ℝ))=1 := by
      rw [← bernstein_one,hab,one_pow]
    have wt (s : Fin 4 → Bool) :
        (∏ i, if s i then p else 1-p) = ∑ k, t k*(numerator k.val (heads s):ℝ) := by
      rw [← bernstein_weight a b _ (show heads s ≤ 4 by
        simpa [heads] using (Finset.card_filter_le (s:=univ) (p:=fun i => s i=true)))]
      have w (i : Fin 4) : (if s i then p else 1-p) =
          (if s i then 41*a+b else 1)*(if s i then 1 else 159*a) := by
        cases s i <;> simp [a,b] <;> ring
      simp only [w,Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_const_one,
        Finset.prod_const,one_mul,mul_one]
      congr 2
      have ec := Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun i => s i=true)
      change _ + _=4 at ec
      have nfalse : (univ.filter (fun i => ¬s i=true)).card = 4-heads s := by
        unfold heads
        omega
      rw [nfalse,mul_pow]
    intro x
    let u := (phi (left4 x):ℝ)+(phi (right4 x):ℝ)
    let v := (flux (left4 x):ℝ)-(flux (right4 x):ℝ)
    let z (s : Fin 4 → Bool) := (phi (next4 x s):ℝ)
    have single (k : Fin 5) :
        t k*(denominator k.val:ℝ)*(10001*u) ≤
        20000*((∑ s, (t k*(numerator k.val (heads s):ℝ))*z s) + t k*(denominator k.val:ℝ)*v) := by
      have hv : 10001*u*(denominator k.val:ℝ) ≤
          20000*((∑ s, (numerator k.val (heads s):ℝ)*z s)+v*(denominator k.val:ℝ)) := by
        dsimp only [u,v,z]
        exact_mod_cast (coeff k x)
      have ht : 0 ≤ t k := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)
      simp_rw [mul_assoc (t k) _ (z _)]
      rw [← Finset.mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left hv ht]
    have all := Finset.sum_le_sum (s:=univ) (fun k _ => single k)
    rw [← Finset.sum_mul,total,one_mul,← Finset.mul_sum,Finset.sum_add_distrib,
      ← Finset.sum_mul,total,one_mul,Finset.sum_comm] at all
    simp_rw [← Finset.sum_mul,← wt] at all
    change 10001 / 10000 / 2 * u ≤ (∑ s, (∏ i, if s i then p else 1-p)*z s) +
      (flux (left4 x):ℝ) - (flux (right4 x):ℝ)
    dsimp only [v] at all
    linarith only [all]

  let data : List (ℕ × ℕ) := [(437,129945),(17,29916),(392,95795),(167,67028),(417,29130),(192,145230),(217,31433),(117,6350),(242,144534),(153,26838),(278,144534),(528,17652),(53,41428),(178,27280),(553,16822),(203,66269),(328,95795),(453,44846),(103,5488),(603,14270),(283,31433),(408,78316),(208,127514),(333,29130),(458,405),(233,66269),(483,42453),(288,145230),(313,129945),(238,27280),(18,18251),(393,44846),(518,53236),(293,67028),(418,405),(118,39153),(243,26838),(523,37284),(423,42453),(73,33887),(154,39153),(279,6350),(454,53236),(229,5488),(479,37284),(384,17652),(139,33887),(389,16822),(239,41428),(399,14270),(174,18251),(299,29916)]
  let features : List (ℕ × ℤ × (Fin 4 → ℤ)) := data.map fun d =>
    (d.2, if d.1=437 then 12173 else if d.1=17 then 130 else if d.1=313 then -12173 else if d.1=299 then -130 else 0, fun i => Int.ofNat (d.1 / 5^i.val % 5)-2)

  have initial_mass : (∑ i, budget features i) = 9999970 := by
    rw [Fin.sum_univ_four]
    decide

  have sufficient (coeff : ∀ k : Fin 5, CoefficientLaw (energy features) (flow features) k.val) :
      OMA.R_mo_479618_R2.H3 := by
    intro Ω _ μ _ p C hp hp' hm hi h n
    let c (i : Fin 4) := (budget features i:ℝ)
    have hc : 0 < ∑ i, c i := by
      have hn : (0:ℤ) < ∑ i, budget features i := by rw [initial_mass]; decide
      dsimp [c]
      exact_mod_cast hn
    have lower := geometric_from_local
      (lam:=10001/10000) (phi:=fun z => (energy features z:ℝ))
      (flux:=fun z => (flow features z:ℝ)) (by linarith only [hp] : 0 ≤ p) hp' (by norm_num)
      (combine_coefficients coeff hp hp') c hc (fun z => by
        dsimp only [c]
        exact_mod_cast energy_bound_int features z) (fun z hz => by
        dsimp only [c]
        exact_mod_cast energy_axis_int features z hz) μ C hm hi h n
    linarith only [lower, show (0:ℝ) ≤ (10001/10000:ℝ)^n by positivity]
  apply sufficient
  exact Fin.cases low high

end OMA.R_mo_479618_R2_H3_R1
