import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1

/-!
Varnavides counting over all affine copies of the interval. A good affine
frame is encoded by one progression it contains and the start and step of
that progression within the frame.
-/

namespace Erdos142Varnavides

open Finset

lemma count_frames {p : ℕ} [Fact p.Prime] (M : ℕ) (A : Finset (ZMod p)) :
    let D := (univ : Finset (ZMod p)).erase 0
    let F := (univ : Finset (ZMod p)) ×ˢ D
    let hits (u : ZMod p × ZMod p) :=
      (Icc 1 M).filter fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A
    ∑ u ∈ F, (hits u).card = M * (D.card * A.card) := by
  intro D F hits
  have translate (i : ℕ) (d : ZMod p) :
      ∑ a : ZMod p, (if a + (i : ZMod p) * d ∈ A then (1 : ℕ) else 0) = A.card := by
    have h := Equiv.sum_comp (Equiv.addRight ((i : ZMod p) * d))
      (fun a : ZMod p => if a ∈ A then (1 : ℕ) else 0)
    change (∑ a : ZMod p, (if a + (i : ZMod p) * d ∈ A then (1 : ℕ) else 0)) = _ at h
    exact h.trans (by simp)
  have hhit (u : ZMod p × ZMod p) :
      (hits u).card = ∑ i ∈ Icc 1 M,
        if u.1 + (i : ZMod p) * u.2 ∈ A then (1 : ℕ) else 0 := by
    simp [hits, sum_ite]
  calc
    _ = ∑ i ∈ Icc 1 M, ∑ u ∈ F,
          if u.1 + (i : ZMod p) * u.2 ∈ A then (1 : ℕ) else 0 := by
      simp_rw [hhit]
      exact sum_comm
    _ = _ := by
      have hrow (i : ℕ) : (∑ u ∈ F,
          if u.1 + (i : ZMod p) * u.2 ∈ A then (1 : ℕ) else 0) = D.card * A.card := by
        simp only [F, sum_product]
        rw [sum_comm]
        simp [translate]
      simp [hrow]

lemma frames_injection {k M p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hMp : M < p)
    (α : ℝ) (A : Finset (ZMod p))
    (hex : ∀ S : Finset ℕ, S ⊆ Icc 1 M → (α / 2) * (M : ℝ) < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    let D := (univ : Finset (ZMod p)).erase 0
    let F := (univ : Finset (ZMod p)) ×ˢ D
    let hits (u : ZMod p × ZMod p) :=
      (Icc 1 M).filter fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A
    let G := F.filter fun u => (α / 2) * (M : ℝ) < (hits u).card
    let B := (univ : Finset (ZMod p × ZMod p)).filter
      fun u => u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
    G.card ≤ M ^ 2 * B.card := by
  classical
  intro D F hits G B
  have witness (u : {u // u ∈ G}) :
      ∃ a d : ℕ, a ∈ Icc 1 M ∧ d ∈ Icc 1 M ∧
        ∀ i < k, a + i * d ∈ hits u.val := by
    obtain ⟨a,d,hd,h⟩ := hex (hits u.val) (filter_subset _ _) (mem_filter.mp u.property).2
    have ha := (mem_filter.mp (h 0 (by omega))).1
    have had := (mem_filter.mp (h 1 (by omega))).1
    refine ⟨a, d, by simpa using ha, mem_Icc.mpr ⟨hd, ?_⟩, h⟩
    have hlim := (mem_Icc.mp had).2
    omega
  choose a d h using witness
  have step_ne (u : {u // u ∈ G}) : (d u : ZMod p) ≠ 0 := by
    have hdi := mem_Icc.mp (h u).2.1
    intro hz
    have he := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hdi.2.trans_lt hMp), ZMod.val_zero] at he
    omega
  let code (u : {u // u ∈ G}) :=
    ((u.val.1 + (a u : ZMod p) * u.val.2, (d u : ZMod p) * u.val.2), (a u, d u))
  let target : Finset ((ZMod p × ZMod p) × ℕ × ℕ) := B ×ˢ (Icc 1 M ×ˢ Icc 1 M)
  have hcode : Set.MapsTo code (G.attach : Set _) (target : Set _) := by
    intro u _
    have hD : u.val.2 ∈ D := (mem_product.mp (mem_filter.mp u.property).1).2
    have hu : u.val.2 ≠ 0 := (mem_erase.mp hD).1
    change code u ∈ target
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, mul_ne_zero (step_ne u) hu, ?_⟩,
      mem_product.mpr ⟨(h u).1, (h u).2.1⟩⟩
    intro i
    have hi := (mem_filter.mp ((h u).2.2 i.val i.isLt)).2
    convert hi using 1
    push_cast
    ring
  have hinj : Set.InjOn code (G.attach : Set _) := by
    intro u _ v _ huv
    have ha : a u = a v := congrArg (fun z => z.2.1) huv
    have hd : d u = d v := congrArg (fun z => z.2.2) huv
    have hs : (d u : ZMod p) * u.val.2 = (d v : ZMod p) * v.val.2 :=
      congrArg (fun z => z.1.2) huv
    rw [← hd] at hs
    have hstep := mul_left_cancel₀ (step_ne u) hs
    have hb : u.val.1 + (a u : ZMod p) * u.val.2 =
        v.val.1 + (a v : ZMod p) * v.val.2 := congrArg (fun z => z.1.1) huv
    rw [ha, hstep] at hb
    exact Subtype.ext (Prod.ext (add_right_cancel hb) hstep)
  have hc := card_le_card_of_injOn code hcode hinj
  simpa [target, pow_two, mul_assoc, mul_comm, mul_left_comm] using hc

end Erdos142Varnavides

namespace Erdos142Varnavides

open Finset

lemma supersaturation {k M p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hM : 2 ≤ M) (hMp : M < p)
    (α : ℝ) (A : Finset (ZMod p)) (hα : 0 < α) (hdensity : α * (p : ℝ) ≤ A.card)
    (hex : ∀ S : Finset ℕ, S ⊆ Icc 1 M → (α / 2) * (M : ℝ) < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ (M : ℝ) ^ 2 *
      ((univ.filter fun u : ZMod p × ZMod p => u.2 ≠ 0 ∧
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card : ℝ) := by
  classical
  let D := (univ : Finset (ZMod p)).erase 0
  let F := (univ : Finset (ZMod p)) ×ˢ D
  let hits (u : ZMod p × ZMod p) :=
    (Icc 1 M).filter fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A
  let G := F.filter fun u => (α / 2) * (M : ℝ) < (hits u).card
  let B := (univ : Finset (ZMod p × ZMod p)).filter
    fun u => u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hd : D.card = p - 1 := by simp [D, ZMod.card]
  have hf : F.card = p * D.card := by simp [F, ZMod.card]
  have hD : (D.card : ℝ) = (p : ℝ) - 1 := by
    rw [hd, Nat.cast_sub (Fact.out : Nat.Prime p).one_lt.le]
    norm_num
  have hF : (F.card : ℝ) = (p : ℝ) * (D.card : ℝ) := by exact_mod_cast hf
  have hsum : ∑ u ∈ F, (hits u).card = M * (D.card * A.card) := count_frames M A
  have hsumR : ∑ u ∈ F, ((hits u).card : ℝ) = (M : ℝ) * ((D.card : ℝ) * A.card) := by
    exact_mod_cast hsum
  have lower : (α * (F.card : ℝ)) * M ≤ ∑ u ∈ F, ((hits u).card : ℝ) := calc
    _ = ((M : ℝ) * D.card) * (α * p) := by rw [hF]; ring
    _ ≤ ((M : ℝ) * D.card) * A.card := mul_le_mul_of_nonneg_left hdensity (by positivity)
    _ = _ := by rw [hsumR]; ring
  have upper : ∑ u ∈ F, ((hits u).card : ℝ) ≤
      (F.card : ℝ) * ((α / 2) * M) + (G.card : ℝ) * M := calc
    _ ≤ ∑ u ∈ F, ((α / 2) * (M : ℝ) +
        if (α / 2) * (M : ℝ) < (hits u).card then (M : ℝ) else 0) := by
      refine sum_le_sum fun u _ => ?_
      split_ifs with hu
      · have hcard : (hits u).card ≤ M := by
          simpa [hits] using (card_le_card (filter_subset
            (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A) (Icc 1 M)))
        have ht : ((hits u).card : ℝ) ≤ M := by exact_mod_cast hcard
        have ha : 0 ≤ α / 2 * (M : ℝ) := by positivity
        linarith
      · simpa using le_of_not_gt hu
    _ = _ := by simp [sum_add_distrib, sum_ite, G, nsmul_eq_mul]
  have hgood : (α / 2) * (F.card : ℝ) ≤ G.card := by
    apply (mul_le_mul_iff_left₀ hm).mp
    have hh := lower.trans upper
    nlinarith only [hh]
  have hall : G.card ≤ M ^ 2 * B.card := frames_injection hk hMp α A hex
  calc
    _ = (α / 2) * F.card := by rw [hF, hD]; ring
    _ ≤ (G.card : ℝ) := hgood
    _ ≤ (M : ℝ) ^ 2 * B.card := by exact_mod_cast hall

end Erdos142Varnavides

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  intro k M p hp
  letI : Fact p.Prime := ⟨hp⟩
  exact Erdos142Varnavides.supersaturation (p := p)
