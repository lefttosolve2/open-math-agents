import OMAStatements.S_mo_234811
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
open OMA.S_mo_234811
namespace OMAAux_S_mo_234811
lemma tang (e : ℕ) (x0 x : ℝ) (h0 : 0 ≤ x0) (h1 : ((e : ℝ) + 2) * x0 ≤ 1) (xa : 0 ≤ x) (xb : x ≤ 1) :
    x * (1 - x) ^ (e + 1) ≤
      x0 * (1 - x0) ^ (e + 1) + ((1 - x0) ^ e * (1 - ((e : ℝ) + 2) * x0)) * (x - x0) := by
  set c : ℝ := (1 - x0) ^ e * (1 - ((e : ℝ) + 2) * x0) with hc
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have x01 : x0 ≤ 1 := by nlinarith
  let g : ℝ → ℝ := fun y => x0 * (1 - x0) ^ (e + 1) + c * (y - x0) - y * (1 - y) ^ (e + 1)
  have deriv_g : ∀ y, HasDerivAt g (c - (1 - y) ^ e * (1 - ((e : ℝ) + 2) * y)) y := by
    intro y
    have a : HasDerivAt (fun y : ℝ => c * (y - x0)) (c * 1) y :=
      ((hasDerivAt_id y).sub_const x0).const_mul c
    have b : HasDerivAt (fun y : ℝ => y * (1 - y) ^ (e + 1))
        (1 * (1 - y) ^ (e + 1) + y * (((e + 1 : ℕ) : ℝ) * (1 - y) ^ (e + 1 - 1) * (-1))) y :=
      (hasDerivAt_id y).mul (((hasDerivAt_id y).const_sub 1).pow (e + 1))
    have := (a.const_add (x0 * (1 - x0) ^ (e + 1))).sub b
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun y => (deriv_g y).continuousAt
  have gx0 : g x0 = 0 := by simp [g]
  have anti : ∀ a b : ℝ, a ≤ b → ((e : ℝ) + 2) * b ≤ 1 →
      (1 - b) ^ e * (1 - ((e : ℝ) + 2) * b) ≤ (1 - a) ^ e * (1 - ((e : ℝ) + 2) * a) := by
    intro a b hab hb
    have b1 : b ≤ 1 := by
      by_contra h
      nlinarith
    refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) ?_ (by linarith) (pow_nonneg (by linarith) _)
    nlinarith
  suffices 0 ≤ g x by
    simp only [g] at this
    linarith
  rcases le_total x0 x with h | h
  · have mono : MonotoneOn g (Set.Icc x0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn
        (fun y _ => (deriv_g y).hasDerivWithinAt) (fun y hy => ?_)
      rw [interior_Icc] at hy
      rw [sub_nonneg]
      by_cases hy' : ((e : ℝ) + 2) * y ≤ 1
      · exact anti x0 y hy.1.le hy'
      · have : (1 - y) ^ e * (1 - ((e : ℝ) + 2) * y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith [hy.2]) _) (by linarith)
        have c0 : 0 ≤ c := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
        linarith
    have := mono ⟨le_rfl, x01⟩ ⟨h, xb⟩ h
    rwa [gx0] at this
  · have an : AntitoneOn g (Set.Icc 0 x0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn
        (fun y _ => (deriv_g y).hasDerivWithinAt) (fun y hy => ?_)
      rw [interior_Icc] at hy
      rw [sub_nonpos]
      exact anti y x0 hy.2.le h1
    have := an ⟨xa, h⟩ ⟨h0, le_rfl⟩ h
    rwa [gx0] at this

noncomputable def P (d : ℕ) : ℝ := ∏ i ∈ Finset.range d, ((2 : ℝ) ^ d - 2 ^ i)

lemma P_succ (d : ℕ) : P (d + 1) = 2 ^ d * P d * (2 ^ (d + 1) - 1) := by
  unfold P
  rw [Finset.prod_range_succ', pow_zero]
  congr 1
  have : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) - 2 ^ (i + 1)) = 2 * (2 ^ d - 2 ^ i) := by
    intro i _
    rw [pow_succ, pow_succ]
    ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

lemma P_nonneg (d : ℕ) : 0 ≤ P d := by
  refine Finset.prod_nonneg fun i hi => ?_
  have : (2 : ℝ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le
  linarith

lemma two_pow_sub (d : ℕ) : ((2 : ℝ) ^ d - 1) ^ d ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp
  · refine pow_ne_zero _ ?_
    have : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) h.ne'
    linarith

lemma split_li {W : Type} [AddCommGroup W] [Module (ZMod 2) W] {d : ℕ} (v : Fin (d + 1) → W) :
    LinearIndependent (ZMod 2) v ↔
      v 0 ≠ 0 ∧ LinearIndependent (ZMod 2) ((Submodule.span (ZMod 2) {v 0}).mkQ ∘ Fin.tail v) := by
  constructor
  · intro h
    refine ⟨h.ne_zero 0, ?_⟩
    have h' : LinearIndependent (ZMod 2) (Fin.cons (v 0) (Fin.tail v) : Fin (d + 1) → W) := by
      rwa [Fin.cons_self_tail]
    rw [linearIndependent_finCons] at h'
    refine h'.1.map ?_
    rw [Submodule.ker_mkQ]
    exact (Submodule.disjoint_span_singleton' (h.ne_zero 0)).mpr h'.2
  · rintro ⟨h0, h⟩
    have h' : LinearIndependent (ZMod 2) (Fin.cons (v 0) (Fin.tail v) : Fin (d + 1) → W) := by
      rw [linearIndependent_finCons]
      refine ⟨h.of_comp _, fun mem => h0 ?_⟩
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp mem
      have q := congrArg (Submodule.span (ZMod 2) {v 0}).mkQ hg
      rw [map_sum] at q
      have z : (Submodule.span (ZMod 2) {v 0}).mkQ (v 0) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)
      rw [z] at q
      simp only [map_smul] at q
      have g0 := Fintype.linearIndependent_iff.mp h g q
      rw [← hg]
      exact Finset.sum_eq_zero fun i _ => by rw [g0 i, zero_smul]
    rwa [Fin.cons_self_tail] at h'

lemma count_split {α : Type} [Fintype α] {d : ℕ} (Q : (Fin (d + 1) → α) → Prop) :
    Nat.card {f : Fin (d + 1) → α // Q f} = ∑ a : α, Nat.card {g : Fin d → α // Q (Fin.cons a g)} := by
  classical
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1 0, Fin.tail f.1, by rw [Fin.cons_self_tail]; exact f.2⟩
      invFun := fun p => ⟨Fin.cons p.1 p.2.1, p.2.2⟩
      left_inv := fun f => Subtype.ext (Fin.cons_self_tail f.1)
      right_inv := fun p => ?_ }
  obtain ⟨a, g, h⟩ := p
  rfl

lemma bound {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (d : ℕ) (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Finite W] [DecidableEq W],
      Module.finrank (ZMod 2) W = d → ∀ c : α → W,
      (Nat.card {f : Fin d → α // LinearIndependent (ZMod 2) (c ∘ f)} : ℝ) ≤
        P d * (((Finset.univ.filter (fun a => c a ≠ 0)).card : ℝ) / (2 ^ d - 1)) ^ d := by
  intro d
  induction d with
  | zero =>
    intro W _ _ _ _ _ c
    have : Nat.card {f : Fin 0 → α // LinearIndependent (ZMod 2) (c ∘ f)} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    simp only [P, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one]
    exact_mod_cast this
  | succ d ih =>
    intro W _ _ _ _ hW c
    haveI := Fintype.ofFinite W
    set A := Finset.univ.filter (fun a => c a ≠ 0) with hA
    set m : W → ℕ := fun v => (Finset.univ.filter (fun a => c a = v)).card with hm
    set N' : ℝ := 2 ^ (d + 1) - 1 with hN
    have N1 : 1 ≤ N' := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hN]
      linarith
    have N0 : (0 : ℝ) < N' := by linarith
    set t := (Finset.univ : Finset W).erase 0 with ht
    have tcard : (t.card : ℝ) = N' := by
      have h1 : Fintype.card W = 2 ^ (d + 1) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), hW, ZMod.card]
      rw [ht, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h1,
        Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rfl
    have maps : ∀ a ∈ A, c a ∈ t := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_univ _⟩
    have fib : ∀ v ∈ t, A.filter (fun a => c a = v) = Finset.univ.filter (fun a => c a = v) := by
      intro v hv
      rw [hA, Finset.filter_filter]
      refine Finset.filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h]
      exact (Finset.mem_erase.mp hv).1
    have group : ∀ h : W → ℝ, ∑ a ∈ A, h (c a) = ∑ v ∈ t, (m v : ℝ) * h v := by
      intro h
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      refine Finset.sum_congr rfl fun v hv => ?_
      have : ∀ a ∈ A.filter (fun a => c a = v), h (c a) = h v := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, fib v hv]
    have summ : ∑ v ∈ t, (m v : ℝ) = A.card := by
      have h := group (fun _ => 1)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
      exact h.symm
    have mle : ∀ v ∈ t, m v ≤ A.card := by
      intro v hv
      simp only [hm]
      rw [← fib v hv]
      exact Finset.card_filter_le _ _
    have step : ∀ a : α, (Nat.card {g : Fin d → α // LinearIndependent (ZMod 2) (c ∘ (Fin.cons a g : Fin (d + 1) → α))} : ℝ) ≤
        if c a ≠ 0 then P d * (((A.card : ℝ) - m (c a)) / (2 ^ d - 1)) ^ d else 0 := by
      intro a
      have iff : ∀ g : Fin d → α, LinearIndependent (ZMod 2) (c ∘ (Fin.cons a g : Fin (d + 1) → α)) ↔
          c a ≠ 0 ∧ LinearIndependent (ZMod 2) (((Submodule.span (ZMod 2) {c a}).mkQ ∘ c) ∘ g) := by
        intro g
        rw [split_li]
        rfl
      split_ifs with ha
      · have e : Nat.card {g : Fin d → α // LinearIndependent (ZMod 2) (c ∘ (Fin.cons a g : Fin (d + 1) → α))} =
            Nat.card {g : Fin d → α // LinearIndependent (ZMod 2) (((Submodule.span (ZMod 2) {c a}).mkQ ∘ c) ∘ g)} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun g => by
            rw [iff]
            exact and_iff_right ha)
        rw [e]
        classical
        have dim : Module.finrank (ZMod 2) (W ⧸ Submodule.span (ZMod 2) {c a}) = d := by
          have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span (ZMod 2) {c a})
          rw [finrank_span_singleton ha, hW] at h1
          omega
        refine (ih _ dim _).trans (le_of_eq ?_)
        have : Finset.univ.filter (fun b => ((Submodule.span (ZMod 2) {c a}).mkQ ∘ c) b ≠ 0) =
            A \ A.filter (fun b => c b = c a) := by
          ext b
          have mem : (Submodule.span (ZMod 2) {c a}).mkQ (c b) = 0 ↔ c b = 0 ∨ c b = c a := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
            constructor
            · rintro ⟨s, hs⟩
              have z2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
              rcases z2 s with rfl | rfl
              · left
                rw [← hs, zero_smul]
              · right
                rw [← hs, one_smul]
            · rintro (h | h)
              · exact ⟨0, by rw [zero_smul, h]⟩
              · exact ⟨1, by rw [one_smul, h]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hA, Function.comp_apply,
            Ne, mem, not_or, not_and]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun _ => h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, h2 h1⟩
        have card : (Finset.univ.filter (fun b => ((Submodule.span (ZMod 2) {c a}).mkQ ∘ c) b ≠ 0)).card
            = A.card - m (c a) := by
          have hv : c a ∈ t := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
          rw [this, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), fib _ hv]
        have hv : c a ∈ t := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
        rw [card, Nat.cast_sub (mle _ hv)]
      · have : IsEmpty {g : Fin d → α // LinearIndependent (ZMod 2) (c ∘ (Fin.cons a g : Fin (d + 1) → α))} :=
          ⟨fun g => ha ((iff g.1).mp g.2).1⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]
    rw [count_split, Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => step a).trans ?_
    rw [← Finset.sum_filter, ← hA, group (fun v => P d * (((A.card : ℝ) - m v) / (2 ^ d - 1)) ^ d)]
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · have : ∀ v ∈ t, (m v : ℝ) * (P d * (((A.card : ℝ) - m v) / (2 ^ d - 1)) ^ d) = 0 := by
        intro v hv
        have : m v = 0 := by
          have := mle v hv
          omega
        rw [this, Nat.cast_zero, zero_mul]
      rw [Finset.sum_eq_zero this, h0]
      simp
    set n' : ℝ := (A.card : ℝ) with hn'
    have n0 : (0 : ℝ) < n' := by
      rw [hn']
      exact_mod_cast hpos
    have key : ∑ v ∈ t, (m v : ℝ) / n' * (1 - (m v : ℝ) / n') ^ d ≤ (1 - 1 / N') ^ d := by
      have xa : ∀ v ∈ t, (0 : ℝ) ≤ (m v : ℝ) / n' := fun v _ => by positivity
      have xb : ∀ v ∈ t, (m v : ℝ) / n' ≤ 1 := by
        intro v hv
        rw [div_le_one n0, hn']
        exact_mod_cast mle v hv
      have xsum : ∑ v ∈ t, (m v : ℝ) / n' = 1 := by
        rw [← Finset.sum_div, summ, div_self n0.ne']
      cases d with
      | zero =>
        simp only [pow_zero, mul_one]
        exact xsum.le
      | succ e =>
        set x0 : ℝ := 1 / N' with hx0
        have x00 : 0 ≤ x0 := by positivity
        have small : ((e : ℝ) + 2) * x0 ≤ 1 := by
          rw [hx0, mul_one_div, div_le_one N0, hN]
          have h : e + 1 + 1 < 2 ^ (e + 1 + 1) := Nat.lt_two_pow_self
          have h' : e + 3 ≤ 2 ^ (e + 1 + 1) := by omega
          have h'' : ((e : ℝ) + 3) ≤ 2 ^ (e + 1 + 1) := by exact_mod_cast h'
          linarith
        set s : ℝ := (1 - x0) ^ e * (1 - ((e : ℝ) + 2) * x0) with hs
        refine (Finset.sum_le_sum fun v hv => tang e x0 _ x00 small (xa v hv) (xb v hv)).trans (le_of_eq ?_)
        rw [← hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, xsum, Finset.sum_const, nsmul_eq_mul, tcard]
        have : N' * x0 = 1 := by rw [hx0, mul_one_div, div_self N0.ne']
        rw [this, sub_self, mul_zero, add_zero, ← mul_assoc, this, one_mul]
    have rew : ∑ v ∈ t, (m v : ℝ) * (P d * ((n' - m v) / (2 ^ d - 1)) ^ d) =
        P d / (2 ^ d - 1) ^ d * n' ^ (d + 1) * ∑ v ∈ t, (m v : ℝ) / n' * (1 - (m v : ℝ) / n') ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have e1 : n' - (m v : ℝ) = n' * (1 - (m v : ℝ) / n') := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ n0.ne']
      have e2 : (m v : ℝ) = n' * ((m v : ℝ) / n') := (mul_div_cancel₀ _ n0.ne').symm
      set y : ℝ := (m v : ℝ) / n' with hy
      rw [e1, e2, div_pow, mul_pow, pow_succ]
      ring
    rw [rew]
    refine (mul_le_mul_of_nonneg_left key ?_).trans (le_of_eq ?_)
    · refine mul_nonneg (div_nonneg (P_nonneg d) ?_) (pow_nonneg n0.le _)
      refine pow_nonneg ?_ _
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      linarith
    · have e : 1 - 1 / N' = 2 * (2 ^ d - 1) / N' := by
        rw [eq_div_iff N0.ne', sub_mul, one_mul, one_div_mul_cancel N0.ne', hN, pow_succ]
        ring
      have nz := two_pow_sub d
      rw [e, P_succ, ← hN, div_pow, mul_pow, div_pow, pow_succ N' d]
      have N'0 := N0.ne'
      field_simp
theorem main_aux : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (∀ G : Matrix (Fin k) (Fin n) (ZMod 2), G.rank = k →
      (infoSets G : ℝ) ≤ pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k) ∧
    ((2 ^ k - 1) ∣ n → ∃ G : Matrix (Fin k) (Fin n) (ZMod 2), G.rank = k ∧
      (infoSets G : ℝ) = pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k)  := by
  classical
  intro n k hk hkn
  have fact : ∀ (G : Matrix (Fin k) (Fin n) (ZMod 2)),
      Nat.card {f : Fin k → Fin n // LinearIndependent (ZMod 2) (G.transpose ∘ f)} = k.factorial * infoSets G := by
    intro G
    set c : Fin n → (Fin k → ZMod 2) := fun j => G.transpose j with hc
    have cc : (G.transpose ∘ ·) = fun f : Fin k → Fin n => c ∘ f := rfl
    set good : Finset (Finset (Fin n)) := Finset.univ.filter
      (fun S => S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => c j)) with hg
    have info : infoSets G = good.card := by
      unfold infoSets
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext S
      simp [hg, hc]
    set F : Finset (Fin k → Fin n) := Finset.univ.filter (fun f => LinearIndependent (ZMod 2) (c ∘ f)) with hF
    have cardF : Nat.card {f : Fin k → Fin n // LinearIndependent (ZMod 2) (G.transpose ∘ f)} = F.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have inj : ∀ f ∈ F, Function.Injective f := by
      intro f hf
      exact ((Finset.mem_filter.mp hf).2.injective).of_comp
    have maps : ∀ f ∈ F, Finset.univ.image f ∈ good := by
      intro f hf
      have fi := inj f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_fin]
      · let g : Fin k → (Finset.univ.image f) := fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have bij : Function.Bijective g := by
          refine ⟨fun a b h => fi (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨i, rfl⟩
        rw [← linearIndependent_equiv (Equiv.ofBijective g bij)]
        exact (Finset.mem_filter.mp hf).2
    rw [cardF, info, Finset.card_eq_sum_card_fiberwise maps]
    have fiber : ∀ S ∈ good, (F.filter (fun f => Finset.univ.image f = S)).card = k.factorial := by
      intro S hS
      obtain ⟨_, Sk, Sli⟩ := Finset.mem_filter.mp hS
      have e0 : Fin k ≃ S := (S.equivFinOfCardEq Sk).symm
      have : (F.filter (fun f => Finset.univ.image f = S)) =
          (Finset.univ : Finset (Fin k ≃ S)).image (fun e i => (e i : Fin n)) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hf, im⟩
          have fi := inj f hf
          have mem : ∀ i, f i ∈ S := fun i => im ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have bij : Function.Bijective (fun i => (⟨f i, mem i⟩ : S)) := by
            refine ⟨fun a b h => fi (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
            have : y ∈ Finset.univ.image f := im.symm ▸ hy
            obtain ⟨i, _, h⟩ := Finset.mem_image.mp this
            exact ⟨i, Subtype.ext h⟩
          exact ⟨Equiv.ofBijective _ bij, rfl⟩
        · rintro ⟨e, rfl⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact (linearIndependent_equiv e).mpr Sli
          · ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              exact (e i).2
            · intro hy
              exact ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]⟩
      rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_equiv e0, Fintype.card_fin]
      intro a b h
      exact Equiv.ext fun i => Subtype.ext (congrFun h i)
    rw [Finset.sum_congr rfl fiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have kf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have Nk : (0 : ℝ) < 2 ^ k - 1 := by
    have : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have rk : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := Module.finrank_fin_fun (ZMod 2)
  have pg : pgBases k = P k / k.factorial := rfl
  constructor
  · intro G _
    have h := bound (α := Fin n) k (Fin k → ZMod 2) rk (fun j => G.transpose j)
    have e : (fun j => G.transpose j) = G.transpose := rfl
    rw [e, fact G, Nat.cast_mul] at h
    have le : ∀ B : Finset (Fin n), ((B.card : ℝ) / (2 ^ k - 1)) ^ k ≤ ((n : ℝ) / (2 ^ k - 1)) ^ k := by
      intro B
      have : (B.card : ℝ) ≤ n := by
        have h := Finset.card_le_univ B
        rw [Fintype.card_fin] at h
        exact_mod_cast h
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) Nk.le) (div_le_div_of_nonneg_right this Nk.le) k
    have h2 : (k.factorial : ℝ) * infoSets G ≤ P k * ((n : ℝ) / (2 ^ k - 1)) ^ k :=
      h.trans (mul_le_mul_of_nonneg_left (le _) (P_nonneg k))
    rw [pg, div_mul_eq_mul_div, le_div_iff₀ kf, mul_comm]
    exact h2
  · intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    have npos : 0 < n := by omega
    have spos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs
        omega
      · exact h
    have cardV : Fintype.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have e : Fin n ≃ {v : Fin k → ZMod 2 // v ≠ 0} × Fin s :=
      Fintype.equivOfCardEq (by rw [Fintype.card_prod, cardV, Fintype.card_fin, Fintype.card_fin, hs])
    let c : Fin n → (Fin k → ZMod 2) := fun j => (e j).1.val
    let G : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j => c j i
    have Gt : G.transpose = c := rfl
    have rank : G.rank = k := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have col : G.col = c := rfl
      have top : Submodule.span (ZMod 2) (Set.range c) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        by_cases hv : v = 0
        · rw [hv]
          exact zero_mem _
        · refine Submodule.subset_span ⟨e.symm (⟨v, hv⟩, ⟨0, spos⟩), ?_⟩
          simp [c]
      rw [col, top, finrank_top, rk]
    refine ⟨G, rank, ?_⟩
    have cnt : Nat.card {f : Fin k → Fin n // LinearIndependent (ZMod 2) (c ∘ f)} =
        Nat.card {g : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) g} * s ^ k := by
      have : s ^ k = Nat.card (Fin k → Fin s) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [this, ← Nat.card_prod]
      refine Nat.card_congr
        { toFun := fun f => (⟨c ∘ f.1, f.2⟩, fun i => (e (f.1 i)).2)
          invFun := fun p => ⟨fun i => e.symm (⟨p.1.1 i, p.1.2.ne_zero i⟩, p.2 i), by
            have : c ∘ (fun i => e.symm (⟨p.1.1 i, p.1.2.ne_zero i⟩, p.2 i)) = p.1.1 := by
              funext i
              simp [c]
            rw [this]
            exact p.1.2⟩
          left_inv := fun f => by
            apply Subtype.ext
            funext i
            exact e.symm_apply_apply (f.1 i)
          right_inv := fun p => by
            obtain ⟨⟨g, hg⟩, h⟩ := p
            refine Prod.ext (Subtype.ext ?_) ?_
            · funext i
              simp [c]
            · funext i
              simp }
    have total : (Nat.card {g : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) g} : ℝ) = P k := by
      rw [card_linearIndependent (K := ZMod 2) (V := Fin k → ZMod 2) (k := k) (le_of_eq rk.symm), rk, ZMod.card, P,
        Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => (((2 : ℕ) ^ k - 2 ^ i : ℕ) : ℝ))]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hi).le)]
      push_cast
      rfl
    have h := fact G
    rw [Gt, cnt] at h
    have h' := congrArg (fun z : ℕ => (z : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_pow] at h'
    rw [total] at h'
    have ns : (n : ℝ) / (2 ^ k - 1) = s := by
      rw [div_eq_iff Nk.ne', mul_comm, hs]
      push_cast [Nat.one_le_two_pow]
      ring
    rw [ns, pg, div_mul_eq_mul_div, eq_div_iff kf.ne', mul_comm]
    exact h'.symm
end OMAAux_S_mo_234811

theorem OMA.solution : type_of% @OMA.S_mo_234811.main := by exact @OMAAux_S_mo_234811.main_aux
