import OMAReductions.R_oeis_a261280_R2
import Mathlib

/-!
# The Stirling-matrix count for chains of set partitions

The partition-to-setoid equivalence, the count by quotient size and the
iteration over chain height are adapted from Mapika’s public reduction:
https://github.com/lefttosolve2/open-math-agents/pull/102566
The higher Bell recurrences there credit Heinz and Kruchinin.
The following matrix argument applies that count to the R2 statement of
@anywheredoor. At height zero the first positive column consists of ones.
One left multiplication sums over the possible positive block counts.
This accounts for the extra power and for column 1 of the finite matrix.
-/

/-! The first positive column of a finite Stirling matrix records the iterated recurrence. -/
namespace BellMatrix
open Finset Matrix

def mat (N : ℕ) : Matrix (Fin (N+2)) (Fin (N+2)) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i.val j.val

theorem entry (T : ℕ → ℕ → ℕ) (base : ∀ n, T 0 n = 1)
    (step : ∀ h n, T (h+1) n = ∑ k ∈ Icc 1 n, Nat.stirlingSecond n k * T h k)
    (h N : ℕ) (i : Fin (N+2)) (hi : 0 < i.val) :
    (mat N ^ (h+1)) i ⟨1, by omega⟩ = T h i.val := by
  induction h generalizing i with
  | zero =>
    rw [base, pow_one]
    obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    change Nat.stirlingSecond i.val 1 = 1
    rw [e, Nat.stirlingSecond_one_right]
  | succ h ih =>
    rw [step, pow_succ', Matrix.mul_apply]
    let F := fun j : Fin (N+2) => (mat N) i j * (mat N ^ (h+1)) j ⟨1, by omega⟩
    let J := (univ : Finset (Fin (N+2))).filter (fun j => 1 ≤ j.val ∧ j.val ≤ i.val)
    change ∑ j, F j = _
    calc
      _ = ∑ j ∈ J, F j := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ no
        have outside : ¬ (1 ≤ j.val ∧ j.val ≤ i.val) := by simpa [J] using no
        change Nat.stirlingSecond i.val j.val * _ = 0
        rcases eq_or_ne j.val 0 with eq|ne
        · obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
          rw [eq,e,Nat.stirlingSecond_succ_zero,zero_mul]
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega),zero_mul]
      _ = _ := by
        apply sum_bij (fun (j : Fin (N+2)) _ => j.val)
        · intro j hj; simpa [J] using hj
        · intro a _ b _ eq; exact Fin.ext eq
        · intro k hk
          obtain ⟨lo,up⟩ := mem_Icc.mp hk
          have klt : k<N+2 := lt_of_le_of_lt up i.isLt
          exact ⟨⟨k,klt⟩,mem_filter.mpr ⟨mem_univ _,lo,up⟩,rfl⟩
        · intro j hj
          have lo : 1 ≤ j.val := ((mem_filter.mp hj).2).1
          change Nat.stirlingSecond i.val j.val * _ = _
          rw [ih j (by omega)]

end BellMatrix

/-! The setoid and partition-chain argument is adapted from @Mapika, OMA PR 102566. -/
namespace BellCount
namespace BellRecurrence
/-- Stirling numbers of the second kind. -/
private def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

/-- `Tl m n` is Kruchinin's T(n, m+1). -/
private def Tl : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ i ∈ Finset.Icc 1 n, S2 n i * Tl m i

end BellRecurrence

namespace BellChains
noncomputable section
open Finset
private abbrev Parts (α : Type) [Fintype α] [DecidableEq α] := Finpartition (Finset.univ : Finset α)
private abbrev Chain (h : ℕ) (α : Type) [Preorder α] := {f : Fin h → α // Antitone f}

section Parts
variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev rel (P : Parts α) := Setoid.ker P.part

private theorem rel_iff (P : Parts α) (a b : α) : rel P a b ↔ b ∈ P.part a := by
  rw [P.mem_part_iff_part_eq_part (by simp) (by simp)]
  exact eq_comm

private theorem refine_iff (P Q : Parts α) : P ≤ Q ↔ rel P ≤ rel Q := by
  constructor
  · intro h a b hab
    obtain ⟨c,hc,hc'⟩ := h (P.part_mem.2 (Finset.mem_univ a))
    apply (rel_iff Q a b).2
    rw [Q.part_eq_of_mem hc (hc' (P.mem_part (by simp)))]
    exact hc' ((rel_iff P a b).1 hab)
  · intro h b hb
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    refine ⟨Q.part a, by simp, fun x hx => (rel_iff Q a x).1 (h ((rel_iff P a x).2 ?_))⟩
    rwa [P.part_eq_of_mem hb ha]

private def partsSetoid : Parts α ≃o Setoid α := by
  classical
  have inv (r : Setoid α) : rel (Finpartition.ofSetoid r) = r := by
    apply Setoid.ext
    intro a b
    rw [rel_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  exact
    { toFun := rel
      invFun := fun r => Finpartition.ofSetoid r
      left_inv := fun p => le_antisymm
        ((refine_iff _ _).2 (inv (rel p)).le) ((refine_iff _ _).2 (inv (rel p)).ge)
      right_inv := inv
      map_rel_iff' := (refine_iff _ _).symm }

private def partsQuotient (P : Parts α) : Quotient (partsSetoid P) ≃ P.parts := by
  let f (a : α) : P.parts := ⟨P.part a, by simp⟩
  have surj : Function.Surjective f := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    exact ⟨a, Subtype.ext (P.part_eq_of_mem hb ha)⟩
  have e : partsSetoid P = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    change P.part a = P.part b ↔ f a = f b
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (Quotient.congrRight (Setoid.ext_iff.mp e)).trans (Setoid.quotientKerEquivOfSurjective f surj)
end Parts

private def relabel {α β : Type} (e : α ≃ β) : Setoid α ≃o Setoid β where
  toFun r := r.comap e.symm
  invFun r := r.comap e
  left_inv r := by ext a b; simp [Setoid.comap_rel]
  right_inv r := by ext a b; simp [Setoid.comap_rel]
  map_rel_iff' := by
    intro r s
    change (r.comap e.symm ≤ s.comap e.symm) ↔ r ≤ s
    constructor
    · intro h a b hab
      simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using
        @h (e a) (e b) (by simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using hab)
    · exact fun h a b hab => h hab

private def chainCongr {α β : Type} [Preorder α] [Preorder β] (h : ℕ) (e : α ≃o β) :
    Chain h α ≃ Chain h β where
  toFun f := ⟨fun i => e (f.val i), e.monotone.comp_antitone f.property⟩
  invFun f := ⟨fun i => e.symm (f.val i), e.symm.monotone.comp_antitone f.property⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

private theorem anti_congr {α : Type} [Preorder α] {a b : α} (h : ℕ) (e : a = b) :
    HEq (@Antitone (Fin h) {x : α // a ≤ x} _ _) (@Antitone (Fin h) {x : α // b ≤ x} _ _) := by
  subst b; rfl

private def chainSnoc {α : Type} [Preorder α] (h : ℕ) :
    Chain (h+1) α ≃ Σ p : α, Chain h {q : α // p ≤ q} where
  toFun f := ⟨f.val (Fin.last h), ⟨fun i => ⟨f.val i.castSucc, f.property (Fin.le_last _)⟩,
    fun i j hij => f.property (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
  invFun u := ⟨Fin.snoc (fun i => (u.2.val i).val) u.1, by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_refl _
      | cast i => simpa using (u.2.val i).property
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (Fin.not_le.mpr (Fin.castSucc_lt_last j) hij)
      | cast i => simpa using u.2.property (show i ≤ j by simpa using hij)⟩
  left_inv f := by
    apply Subtype.ext; funext i; induction i using Fin.lastCases <;> simp
  right_inv u := by
    rcases u with ⟨p,f⟩
    apply Sigma.ext (by simp)
    apply (Subtype.heq_iff_coe_heq (by simp) (anti_congr h (by simp))).mpr
    apply Function.hfunext (by rfl)
    intro i j hij
    have := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_heq (by simp) (by simp)).mpr
    simp

private def peel (h : ℕ) (α : Type) :
    Chain (h+1) (Setoid α) ≃ Σ r : Setoid α, Chain h (Setoid (Quotient r)) :=
  (chainSnoc h).trans (Equiv.sigmaCongrRight fun r => chainCongr h (Setoid.correspondence r))

end
end BellChains

namespace BellChains
noncomputable section
variable {α : Type}

private def classLabel (r : Setoid α) (q : Option (Quotient r)) : Option α → Option (Quotient r)
  | none => q
  | some x => some (Quotient.mk r x)

private abbrev extend (r : Setoid α) (q : Option (Quotient r)) := Setoid.ker (classLabel r q)

theorem restrict_extend (r : Setoid α) (q : Option (Quotient r)) :
    (extend r q).comap some = r := by
  apply Setoid.ext
  intro x y
  change some (Quotient.mk r x) = some (Quotient.mk r y) ↔ r x y
  rw [Option.some.injEq, Quotient.eq]

theorem extend_inj (r : Setoid α) (p q : Option (Quotient r)) (h : extend r p = extend r q) :
    p = q := by
  have eqs (x : α) : p = some (Quotient.mk r x) ↔ q = some (Quotient.mk r x) :=
    Setoid.ext_iff.mp h none (some x)
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b =>
      induction b using Quotient.inductionOn with | _ x =>
        exact (eqs x).2 rfl
  | some a =>
    induction a using Quotient.inductionOn with | _ x =>
      exact ((eqs x).1 rfl).symm

private def extendEquiv : (Σ r : Setoid α, Option (Quotient r)) ≃ Setoid (Option α) :=
  Equiv.ofBijective (fun p => extend p.1 p.2) (by
    constructor
    · rintro ⟨r,p⟩ ⟨s,q⟩ h
      have h' := congrArg (fun z : Setoid (Option α) => z.comap some) h
      change (extend r p).comap some = (extend s q).comap some at h'
      rw [restrict_extend, restrict_extend] at h'
      subst s
      exact congrArg (Sigma.mk r) (extend_inj r p q h)
    · intro s
      let r := s.comap some
      by_cases h : ∃ x, s none (some x)
      · obtain ⟨x,hx⟩ := h
        refine ⟨⟨r,some (Quotient.mk r x)⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · change some (Quotient.mk r x) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans hx h, fun h => s.trans (s.symm hx) h⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r x) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans h (s.symm hx), fun h => s.trans h hx⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl
      · refine ⟨⟨r,none⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,h'⟩).elim⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,s.symm h'⟩).elim⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl)

theorem count_none (r : Setoid α) [Finite α] :
    Nat.card (Quotient (extend r none)) = Nat.card (Quotient r) + 1 := by
  classical
  have surj : Function.Surjective (classLabel r none) := by
    intro q; cases q with
    | none => exact ⟨none,rfl⟩
    | some q => induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  let := Fintype.ofFinite (Quotient r)
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)]
  simp [Nat.card_eq_fintype_card]

theorem count_some (r : Setoid α) (c : Quotient r) :
    Nat.card (Quotient (extend r (some c))) = Nat.card (Quotient r) := by
  let f : Option α → Quotient r := Option.elim' c (Quotient.mk r)
  have eqrel : extend r (some c) = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    cases a <;> cases b <;> exact Option.some_inj
  have surj : Function.Surjective f := by
    intro q; induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  rw [eqrel]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)
end
end BellChains

namespace BellChains
noncomputable section
open Finset BellRecurrence
local instance finiteSetoid {α : Type} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) (fun _ _ h => Setoid.ext fun a b =>
    Iff.of_eq (congrFun (congrFun h a) b))
local instance setoidFintype {α : Type} [Finite α] : Fintype (Setoid α) := Fintype.ofFinite _

private def weights (α : Type) [Finite α] (f : ℕ → ℕ) : ℕ :=
  ∑ r : Setoid α, f (Nat.card (Quotient r))

theorem weights_congr {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (f : ℕ → ℕ) :
    weights α f = weights β f := by
  apply Fintype.sum_equiv (relabel e).toEquiv
  intro r
  apply congrArg f
  apply Nat.card_congr
  apply Quotient.congr e
  intro x y
  change r x y ↔ r (e.symm (e x)) (e.symm (e y)); simp

theorem weights_option (α : Type) [Finite α] (f : ℕ → ℕ) :
    weights (Option α) f = weights α (fun k => k*f k+f (k+1)) := by
  classical
  let (r : Setoid α) := Fintype.ofFinite (Quotient r)
  unfold weights
  rw [← extendEquiv.sum_comp (fun r : Setoid (Option α) => f (Nat.card (Quotient r))), Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_option]
  change f (Nat.card (Quotient (extend r none))) +
    (∑ x : Quotient r, f (Nat.card (Quotient (extend r (some x))))) = _
  simp [count_none,count_some,Nat.card_eq_fintype_card,add_comm]

theorem s2_high (n k : ℕ) (h : n < k) : S2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [S2]
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [S2,ih _ (by omega),ih _ (by omega)]; simp

theorem s2_shift (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (n+2), S2 (n+1) k * f k) =
      ∑ k ∈ range (n+1), S2 n k * (k*f k+f (k+1)) := by
  let g (k : ℕ) := S2 n k * (k*f k)
  have shift : (∑ k ∈ range (n+1), g (k+1)) = ∑ k ∈ range (n+1), g k := by
    have e := sum_range_succ' g (n+1)
    rw [sum_range_succ] at e
    simpa [g,s2_high n (n+1) (by omega)] using e.symm
  rw [sum_range_succ' _ (n+1)]
  simp only [S2,zero_mul,add_zero,add_mul,mul_add,sum_add_distrib]
  congr 1
  rw [← sum_add_distrib]
  convert shift using 1
  apply sum_congr rfl
  intro k _
  dsimp [g]
  ring

theorem weights_stirling (n : ℕ) (f : ℕ → ℕ) :
    weights (Fin n) f = ∑ k ∈ range (n+1), S2 n k * f k := by
  induction n generalizing f with
  | zero =>
    have : Subsingleton (Setoid (Fin 0)) := ⟨fun p q => Setoid.ext fun a _ => a.elim0⟩
    let : Unique (Setoid (Fin 0)) := uniqueOfSubsingleton ⊥
    simp [weights,S2]
  | succ n ih =>
    rw [weights_congr (finSuccEquiv n) f,weights_option,ih,s2_shift]

end
end BellChains

namespace BellChains
noncomputable section
open Finset BellRecurrence
local instance {α : Type} [Finite α] : Finite (Setoid α) := finiteSetoid
local instance {α : Type} [Finite α] : Fintype (Setoid α) := setoidFintype

private theorem zero_chains (α : Type) [Preorder α] : Nat.card (Chain 0 α) = 1 := by
  have : Subsingleton (Chain 0 α) := ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
  apply Nat.card_of_subsingleton ⟨Fin.elim0, fun {i} => i.elim0⟩

theorem chain_stirling (h : ℕ) (α : Type) [Finite α] [Nonempty α] :
    Nat.card (Chain h (Setoid α)) = Tl h (Nat.card α) := by
  induction h generalizing α with
  | zero => rw [zero_chains,Tl]
  | succ h ih =>
    rw [Nat.card_congr (peel h α),Nat.card_sigma]
    change (∑ r : Setoid α, Nat.card (Chain h (Setoid (Quotient r)))) = _
    calc
      _ = weights α (Tl h) := by
        apply sum_congr rfl
        intro r _
        have : Nonempty (Quotient r) := ‹Nonempty α›.map (Quotient.mk r)
        exact ih (Quotient r)
      _ = _ := ?_
    rw [weights_congr (Finite.equivFin α) (Tl h),weights_stirling,Tl]
    have npos : 0 < Nat.card α := Nat.card_pos
    have r : range (Nat.card α + 1) = insert 0 (Icc 1 (Nat.card α)) := by
      ext j
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [r,sum_insert (by simp)]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
    simp [hk,S2]

theorem chain_value (n : ℕ) (hn : 0<n) :
    OMA.S_oeis_a261280.a n = Tl n n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  change Nat.card (Chain n (Parts (Fin n))) = _
  rw [Nat.card_congr (chainCongr n (partsSetoid (α := Fin n))),chain_stirling]
  simp

end
end BellChains

namespace BellRecurrence
theorem s_eq : ∀ n k, S2 n k = Nat.stirlingSecond n k
  | 0, 0 => rfl
  | 0, _+1 => rfl
  | _+1, 0 => rfl
  | n+1, k+1 => by rw [S2, Nat.stirlingSecond_succ_succ, s_eq n (k+1), s_eq n k]
end BellRecurrence
end BellCount

namespace BellCount.BellRecurrence
theorem matrix_count : OMA.R_oeis_a261280_R2.H1 := by
  intro n hn
  rw [BellChains.chain_value n hn]
  symm
  exact BellMatrix.entry Tl (fun _ => rfl)
    (fun h k => by simp only [Tl, s_eq]) n n (Fin.castSucc (Fin.last n)) hn
end BellCount.BellRecurrence

theorem OMA.solution : OMA.R_oeis_a261280_R2.H1 := BellCount.BellRecurrence.matrix_count
