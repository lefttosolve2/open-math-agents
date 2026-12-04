import OMAStatements.S_mo_463094
import Mathlib

namespace OMA.MO463094

open Ordinal Cardinal OMA.S_mo_463094

lemma w1_aleph0 : ℵ₀ ≤ Cardinal.aleph.{0} 1 := aleph0_le_aleph 1

lemma omega_lt_w1 : ω < w1 := by
  unfold w1
  rw [lt_ord, card_omega0]
  exact aleph0_lt_aleph_one

lemma w1_lt_w2 : w1 < w2 := by
  unfold w1 w2
  rw [ord_lt_ord, aleph_lt_aleph]
  exact one_lt_two

lemma w1_succ_lt_w2 : w1 + 1 < w2 :=
  (isSuccLimit_ord (aleph0_le_aleph 2)).add_one_lt w1_lt_w2

lemma add_lt_w1 {a b : Ordinal.{0}} (ha : a < w1) (hb : b < w1) : a + b < w1 :=
  isPrincipal_add_ord w1_aleph0 ha hb

lemma mul_lt_w1 {a b : Ordinal.{0}} (ha : a < w1) (hb : b < w1) : a * b < w1 :=
  isPrincipal_mul_ord w1_aleph0 ha hb

/-- block length `ω·2` -/
noncomputable def d : Ordinal.{0} := ω + ω

lemma d_ne : d ≠ 0 := by
  unfold d
  exact (add_pos omega0_pos omega0_pos).ne'

lemma d_lt_w1 : d < w1 := add_lt_w1 omega_lt_w1 omega_lt_w1

lemma omega_lt_d : ω < d := by
  unfold d
  exact lt_add_of_pos_right _ omega0_pos

lemma fin_succ {m : Ordinal.{0}} (h0 : m ≠ 0) (h : m < ω) : ∃ n, m = n + 1 ∧ n < ω := by
  obtain ⟨k, rfl⟩ := lt_omega0.1 h
  cases k with
  | zero => exact absurd (by simp) h0
  | succ j => exact ⟨j, by push_cast; rfl, natCast_lt_omega0 j⟩

lemma mid_succ {m : Ordinal.{0}} (h1 : ω < m) (h2 : m < d) : ∃ n, m = n + 1 ∧ ω ≤ n := by
  have hm : ω + (m - ω) = m := Ordinal.add_sub_cancel_of_le h1.le
  have hk : m - ω < ω := by
    unfold d at h2
    rw [← hm] at h2
    exact (add_lt_add_iff_left _).1 h2
  have hk0 : m - ω ≠ 0 := by
    intro h
    rw [h, add_zero] at hm
    exact h1.ne hm
  obtain ⟨n, hn, -⟩ := fin_succ hk0 hk
  refine ⟨ω + n, ?_, le_self_add⟩
  rw [add_assoc, ← hn, hm]

/-- the lag map on a block: `ω ↦ 0`, `n ↦ n+1`, `ω+n+1 ↦ ω+n` -/
noncomputable def gf (m : Ordinal.{0}) : Ordinal.{0} :=
  if m = ω then 0 else if m < ω then m + 1 else pred m

/-- its inverse: `0 ↦ ω`, `n+1 ↦ n`, `ω+n ↦ ω+n+1` -/
noncomputable def ff (m : Ordinal.{0}) : Ordinal.{0} :=
  if m = 0 then ω else if m < ω then pred m else m + 1

lemma add_one_lt_omega {m : Ordinal.{0}} (h : m < ω) : m + 1 < ω :=
  isSuccLimit_omega0.add_one_lt h

lemma gf_lt_omega {m : Ordinal.{0}} (hm : m ≤ ω) : gf m < ω := by
  unfold gf
  split_ifs with h1 h2
  · exact omega0_pos
  · exact add_one_lt_omega h2
  · exact absurd (lt_of_le_of_ne hm h1) h2

lemma gf_lt {m : Ordinal.{0}} (hm : m < d) : gf m < d := by
  unfold gf
  split_ifs with h1 h2
  · exact omega0_pos.trans omega_lt_d
  · exact (add_one_lt_omega h2).trans omega_lt_d
  · exact (pred_le_self m).trans_lt hm

lemma ff_lt {m : Ordinal.{0}} (hm : m < d) : ff m < d := by
  unfold ff
  split_ifs with h1 h2
  · exact omega_lt_d
  · exact (pred_le_self m).trans_lt (h2.trans omega_lt_d)
  · have : ω ≤ m := not_lt.1 h2
    have hl : Order.IsSuccLimit d := by
      unfold d
      exact isSuccLimit_add ω isSuccLimit_omega0
    exact hl.add_one_lt hm

lemma ff_gf {m : Ordinal.{0}} (hm : m < d) : ff (gf m) = m := by
  by_cases h1 : m = ω
  · subst h1; simp [gf, ff]
  by_cases h2 : m < ω
  · have hne : m + 1 ≠ 0 := by simp
    simp [gf, ff, h1, h2, hne, add_one_lt_omega h2, pred_add_one]
  · have h3 : ω < m := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
    obtain ⟨n, rfl, hn⟩ := mid_succ h3 hm
    have hn0 : n ≠ 0 := (omega0_pos.trans_le hn).ne'
    have hn1 : ¬ n < ω := not_lt.2 hn
    simp [gf, ff, h1, h2, pred_add_one, hn0, hn1]

lemma gf_ff {m : Ordinal.{0}} (hm : m < d) : gf (ff m) = m := by
  by_cases h1 : m = 0
  · subst h1; simp [gf, ff]
  by_cases h2 : m < ω
  · obtain ⟨n, rfl, hn⟩ := fin_succ h1 h2
    have hne : n ≠ ω := hn.ne
    simp [gf, ff, h1, h2, pred_add_one, hne, hn]
  · have h3 : ω ≤ m := not_lt.1 h2
    have hne : m + 1 ≠ ω := (lt_of_le_of_lt h3 (lt_add_one m)).ne'
    have hlt : ¬ m + 1 < ω := not_lt.2 (h3.trans le_self_add)
    simp [gf, ff, h1, h2, hne, hlt, pred_add_one]

/-- block-wise application of a map on `Iio d` -/
noncomputable def blk (φ : Ordinal.{0} → Ordinal.{0}) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  d * (ξ / d) + φ (ξ % d)

lemma blk_div {m : Ordinal.{0}} (r : Ordinal.{0}) (hm : m < d) : (d * r + m) / d = r := by
  rw [mul_add_div r d_ne m, div_eq_zero_of_lt hm, add_zero]

lemma blk_mod {m : Ordinal.{0}} (r : Ordinal.{0}) (hm : m < d) : (d * r + m) % d = m := by
  rw [mul_add_mod_self, mod_eq_of_lt hm]

lemma blk_blk {φ χ : Ordinal.{0} → Ordinal.{0}} (hφ : ∀ m < d, φ m < d)
    (hinv : ∀ m < d, χ (φ m) = m) (ξ : Ordinal.{0}) : blk χ (blk φ ξ) = ξ := by
  have hm := mod_lt ξ d_ne
  unfold blk
  rw [blk_div _ (hφ _ hm), blk_mod _ (hφ _ hm), hinv _ hm, div_add_mod]

lemma blk_lt_w1 {φ : Ordinal.{0} → Ordinal.{0}} (hφ : ∀ m < d, φ m < d) {ξ : Ordinal.{0}}
    (hξ : ξ < w1) : blk φ ξ < w1 :=
  add_lt_w1 ((mul_div_le ξ d).trans_lt hξ) ((hφ _ (mod_lt ξ d_ne)).trans d_lt_w1)

/-- `ψ`, the block lag bijection of `ω₁` -/
noncomputable def ψ : Set.Iio w1 ≃ Set.Iio w1 where
  toFun x := ⟨blk gf x, blk_lt_w1 (fun _ hm => gf_lt hm) x.2⟩
  invFun x := ⟨blk ff x, blk_lt_w1 (fun _ hm => ff_lt hm) x.2⟩
  left_inv x := Subtype.ext (blk_blk (fun _ hm => gf_lt hm) (fun _ hm => ff_gf hm) x)
  right_inv x := Subtype.ext (blk_blk (fun _ hm => ff_lt hm) (fun _ hm => gf_ff hm) x)

lemma ψ_apply (x : Set.Iio w1) : ((ψ x : Set.Iio w1) : Ordinal.{0}) = blk gf x := rfl

lemma blk_gf_lag (r ξ : Ordinal.{0}) (hξ : ξ ≤ d * r + ω) : blk gf ξ < d * r + ω := by
  have hdec := div_add_mod ξ d
  set q := ξ / d with hq
  set m := ξ % d with hmdef
  have hm : m < d := mod_lt ξ d_ne
  have hqr : q ≤ r := by
    have h1 : ξ < d * (r + 1) := by
      rw [mul_add_one]
      exact hξ.trans_lt ((add_lt_add_iff_left _).2 omega_lt_d)
    exact Order.lt_add_one_iff.1 ((lt_mul_iff_div_lt d_ne).1 h1)
  unfold blk
  rw [← hq, ← hmdef]
  rcases hqr.lt_or_eq with hlt | heq
  · calc d * q + gf m < d * q + d := (add_lt_add_iff_left _).2 (gf_lt hm)
      _ = d * (q + 1) := (mul_add_one d q).symm
      _ ≤ d * r := mul_le_mul_of_nonneg_left (Order.add_one_le_of_lt hlt) zero_le
      _ ≤ d * r + ω := le_self_add
  · rw [heq] at hdec ⊢
    have hmω : m ≤ ω := by
      rw [← hdec] at hξ
      exact (add_le_add_iff_left _).1 hξ
    exact (add_lt_add_iff_left _).2 (gf_lt_omega hmω)

/-- `Φ : ω₁ ≃ ω₁ + 1`, `0 ↦ ω₁`, `n+1 ↦ n`, identity on infinite ordinals -/
noncomputable def Phi (ξ : Ordinal.{0}) : Ordinal.{0} :=
  if ξ = 0 then w1 else if ξ < ω then pred ξ else ξ

noncomputable def PhiInv (η : Ordinal.{0}) : Ordinal.{0} :=
  if η = w1 then 0 else if η < ω then η + 1 else η

lemma Phi_lt {ξ : Ordinal.{0}} (hξ : ξ < w1) : Phi ξ < w1 + 1 := by
  unfold Phi
  split_ifs
  · exact lt_add_one w1
  · exact ((pred_le_self ξ).trans_lt hξ).trans (lt_add_one w1)
  · exact hξ.trans (lt_add_one w1)

lemma PhiInv_lt {η : Ordinal.{0}} (hη : η < w1 + 1) : PhiInv η < w1 := by
  unfold PhiInv
  split_ifs with h1 h2
  · exact omega0_pos.trans omega_lt_w1
  · exact (add_one_lt_omega h2).trans omega_lt_w1
  · exact lt_of_le_of_ne (Order.lt_add_one_iff.1 hη) h1

lemma PhiInv_Phi {ξ : Ordinal.{0}} (hξ : ξ < w1) : PhiInv (Phi ξ) = ξ := by
  by_cases h1 : ξ = 0
  · subst h1; simp [Phi, PhiInv]
  by_cases h2 : ξ < ω
  · obtain ⟨n, rfl, hn⟩ := fin_succ h1 h2
    have hne : n ≠ w1 := (hn.trans omega_lt_w1).ne
    simp [Phi, PhiInv, h1, h2, pred_add_one, hne, hn]
  · have hne : ξ ≠ w1 := hξ.ne
    simp [Phi, PhiInv, h1, h2, hne]

lemma Phi_PhiInv {η : Ordinal.{0}} (hη : η < w1 + 1) : Phi (PhiInv η) = η := by
  by_cases h1 : η = w1
  · subst h1; simp [Phi, PhiInv]
  by_cases h2 : η < ω
  · have hne : η + 1 ≠ 0 := by simp
    simp [Phi, PhiInv, h1, h2, hne, add_one_lt_omega h2, pred_add_one]
  · have h0 : η ≠ 0 := by
      intro h; rw [h] at h2; exact h2 omega0_pos
    simp [Phi, PhiInv, h1, h2, h0]

noncomputable def PhiE : Set.Iio w1 ≃ Set.Iio (w1 + 1) where
  toFun x := ⟨Phi x, Phi_lt x.2⟩
  invFun y := ⟨PhiInv y, PhiInv_lt y.2⟩
  left_inv x := Subtype.ext (PhiInv_Phi x.2)
  right_inv y := Subtype.ext (Phi_PhiInv y.2)

lemma Phi_le (ξ : Ordinal.{0}) : Phi ξ = w1 ∨ Phi ξ ≤ ξ := by
  unfold Phi
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (pred_le_self ξ)
  · exact Or.inr le_rfl

lemma card_eq {α : Ordinal.{0}} (h1 : w1 ≤ α) (h2 : α < w2) : α.card = Cardinal.aleph 1 := by
  apply le_antisymm
  · have h3 : α.card < Cardinal.aleph 2 := lt_ord.1 h2
    have h2' : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph 1) := by
      rw [succ_aleph]
      norm_num
    rw [h2'] at h3
    exact Order.lt_succ_iff.1 h3
  · exact ord_le.1 h1

lemma nonempty_equiv {α : Ordinal.{0}} (h1 : w1 ≤ α) (h2 : α < w2) :
    Nonempty (Set.Iio w1 ≃ Set.Iio α) := by
  apply Cardinal.eq.1
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, card_eq h1 h2]
  unfold w1
  rw [card_ord]

/-- the chosen bijections -/
noncomputable def H : ∀ α : Ordinal.{0}, w1 ≤ α → α < w2 → (Set.Iio w1 ≃ Set.Iio α) :=
  fun α h1 h2 =>
    if hα : α = w1 + 1 then (ψ.trans PhiE).trans (Equiv.setCongr (by rw [hα]))
    else if hβ : α = w1 then Equiv.setCongr (by rw [hβ])
    else Classical.choice (nonempty_equiv h1 h2)

lemma H_succ (h1 : w1 ≤ w1 + 1) (h2 : w1 + 1 < w2) (x : Set.Iio w1) :
    ((H (w1 + 1) h1 h2 x : Set.Iio (w1 + 1)) : Ordinal.{0}) = Phi (blk gf x) := by
  simp only [H, dif_pos]
  rfl

lemma H_w1 (h1 : w1 ≤ w1) (h2 : w1 < w2) (x : Set.Iio w1) :
    ((H w1 h1 h2 x : Set.Iio w1) : Ordinal.{0}) = x := by
  have hne : w1 ≠ w1 + 1 := (lt_add_one w1).ne
  simp only [H, dif_neg hne, dif_pos]
  rfl

lemma gα (γ : Ordinal.{0}) : g H (w1 + 1) γ =
    ot ((fun x : Set.Iio w1 => Phi (blk gf x)) '' {x : Set.Iio w1 | (x : Ordinal.{0}) < γ}) := by
  have hc : w1 ≤ w1 + 1 ∧ w1 + 1 < w2 := ⟨le_self_add, w1_succ_lt_w2⟩
  unfold g
  rw [dif_pos hc]
  congr 2
  funext x
  exact H_succ _ _ x

lemma gβ (γ : Ordinal.{0}) : g H w1 γ =
    ot ((fun x : Set.Iio w1 => (x : Ordinal.{0})) '' {x : Set.Iio w1 | (x : Ordinal.{0}) < γ}) := by
  have hc : w1 ≤ w1 ∧ w1 < w2 := ⟨le_rfl, w1_lt_w2⟩
  unfold g
  rw [dif_pos hc]
  congr 2
  funext x
  exact H_w1 _ _ x

lemma key (r : Ordinal.{0}) (hr : r < w1) :
    ot ((fun x : Set.Iio w1 => Phi (blk gf x)) ''
        {x : Set.Iio w1 | (x : Ordinal.{0}) < d * r + (ω + 1)}) ≤
    ot ((fun x : Set.Iio w1 => (x : Ordinal.{0})) ''
        {x : Set.Iio w1 | (x : Ordinal.{0}) < d * r + (ω + 1)}) := by
  have hcw : d * r + ω < w1 := add_lt_w1 (mul_lt_w1 d_lt_w1 hr) omega_lt_w1
  have hγ : d * r + (ω + 1) = (d * r + ω) + 1 := by rw [add_assoc]
  rw [hγ]
  set c := d * r + ω with hc
  set A := (fun x : Set.Iio w1 => Phi (blk gf x)) '' {x : Set.Iio w1 | (x : Ordinal.{0}) < c + 1}
    with hAdef
  set B := (fun x : Set.Iio w1 => (x : Ordinal.{0})) '' {x : Set.Iio w1 | (x : Ordinal.{0}) < c + 1}
    with hBdef
  have hA : ∀ y ∈ A, y = w1 ∨ y < c := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : (x : Ordinal.{0}) ≤ c := Order.lt_add_one_iff.1 hx
    have hlag := blk_gf_lag r x hx'
    rcases Phi_le (blk gf x) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans_lt hlag)
  have hB : ∀ y, y ≤ c → y ∈ B := fun y hy =>
    ⟨⟨y, hy.trans_lt hcw⟩, Order.lt_add_one_iff.2 hy, rfl⟩
  let F : A → B := fun y =>
    if hy : (y : Ordinal.{0}) = w1 then ⟨c, hB c le_rfl⟩
    else ⟨y, hB y ((hA y y.2).resolve_left hy).le⟩
  have hF : StrictMono F := by
    intro a b hab
    have hab' : (a : Ordinal.{0}) < b := hab
    by_cases hb : (b : Ordinal.{0}) = w1
    · have ha : (a : Ordinal.{0}) ≠ w1 := by rw [← hb]; exact hab'.ne
      have hac : (a : Ordinal.{0}) < c := (hA a a.2).resolve_left ha
      show ((F a : B) : Ordinal.{0}) < ((F b : B) : Ordinal.{0})
      simp only [F, dif_pos hb, dif_neg ha]
      exact hac
    · have hbc : (b : Ordinal.{0}) < c := (hA b b.2).resolve_left hb
      have ha : (a : Ordinal.{0}) ≠ w1 := by
        intro h; rw [h] at hab'; exact absurd (hab'.trans (hbc.trans hcw)) (lt_irrefl _)
      show ((F a : B) : Ordinal.{0}) < ((F b : B) : Ordinal.{0})
      simp only [F, dif_neg hb, dif_neg ha]
      exact hab'
  unfold ot
  exact type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono F hF).ltEmbedding⟩

lemma not_countable_Iio_w1 : ¬ (Set.Iio w1).Countable := by
  intro h
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 h
  rw [Cardinal.mk_Iio_ordinal] at h1
  unfold w1 at h1
  rw [card_ord, lift_aleph] at h1
  simp at h1

end OMA.MO463094

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463094.main) := by
  open OMA.MO463094 OMA.S_mo_463094 Ordinal in
  intro hmain
  have hc := hmain H (w1 + 1) w1 le_self_add w1_succ_lt_w2 (lt_add_one w1)
  have hmaps : Set.MapsTo (fun r => d * r + (ω + 1)) (Set.Iio w1)
      {γ | γ < w1 ∧ g H (w1 + 1) γ ≤ g H w1 γ} := by
    intro r hr
    refine ⟨add_lt_w1 (mul_lt_w1 d_lt_w1 hr)
      (add_lt_w1 omega_lt_w1 (one_lt_omega0.trans omega_lt_w1)), ?_⟩
    rw [gα, gβ]
    exact key r hr
  have h1d : ω + 1 < d := by
    unfold d
    exact (add_lt_add_iff_left ω).2 one_lt_omega0
  have hinj : Set.InjOn (fun r => d * r + (ω + 1)) (Set.Iio w1) := by
    intro r _ s _ h
    have h' := congrArg (· / d) h
    simp only [blk_div _ h1d] at h'
    exact h'
  exact not_countable_Iio_w1 (hmaps.countable_of_injOn hinj hc)
