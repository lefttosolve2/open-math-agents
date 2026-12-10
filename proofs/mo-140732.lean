import OMAStatements.S_mo_140732
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Proof of MO 140732: Maximally Archimedean Subgroups of a Surreal/Hahn Additive Group

We prove all nine conjuncts of `OMA.S_mo_140732.main`:
1. Every nonzero `ℝ`-line `realLine v` is maximally Archimedean (via Dedekind completeness
   of `ℝ`) and isomorphic to `(ℝ, +)`.
2. Every additive-homomorphism graph `twistedArch ψ` is maximally Archimedean and isomorphic
   to `(ℝ, +)`, and `ψ ↦ twistedArch ψ` is injective.
3. The canonical monomial direct sum `ℕ →₀ ℝ` has proper image in `SurrealSeries` (missing
   `fun _ => 1`), yet is isomorphic as an additive group to `SurrealSeries` via `ℚ`-rank `𝔠`.
4. The direct sum over all `ℝ`-lines `RealLineSubgroup →₀ ℝ` is isomorphic as an additive
   group to `SurrealSeries` via `ℝ`-rank `𝔠` (using Erdős-Kaplansky).
5. By contrast, `|MaxArchSubgroup| ≥ |ℝ →+ ℝ| ≥ |B → ℝ| = 𝔠^𝔠 ≥ 2^𝔠 > 𝔠 = |SurrealSeries|`,
   so `MaxArchSubgroup →₀ ℝ`, `RealLineSubgroup → ℝ`, and `MaxArchSubgroup → ℝ` cannot be
   isomorphic as additive groups to `SurrealSeries`.
-/

namespace OMA.P_mo_140732

open OMA.S_mo_140732
open scoped Cardinal

/-! ### Section 1: Lexicographic order lemmas on `SurrealSeries` -/

private lemma lexLt_irrefl (f : SurrealSeries) : ¬ LexLt f f := by
  rintro ⟨n, _, hlt⟩
  exact lt_irrefl _ hlt

private lemma lexLt_asymm {f g : SurrealSeries} (hfg : LexLt f g) : ¬ LexLt g f := by
  rcases hfg with ⟨n₁, h₁, hlt₁⟩
  rintro ⟨n₂, h₂, hlt₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have := h₂ n₁ hlt
    linarith
  · linarith
  · have := h₁ n₂ hgt
    linarith

private lemma lexLt_trans {f g h : SurrealSeries} (hfg : LexLt f g) (hgh : LexLt g h) :
    LexLt f h := by
  rcases hfg with ⟨n₁, h₁, hlt₁⟩
  rcases hgh with ⟨n₂, h₂, hlt₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · refine ⟨n₁, ?_, ?_⟩
    · intro k hk
      exact (h₁ k hk).trans (h₂ k (hk.trans hlt))
    · rw [← h₂ n₁ hlt]
      exact hlt₁
  · refine ⟨n₁, ?_, hlt₁.trans hlt₂⟩
    intro k hk
    exact (h₁ k hk).trans (h₂ k hk)
  · refine ⟨n₂, ?_, ?_⟩
    · intro k hk
      exact (h₁ k (hk.trans hgt)).trans (h₂ k hk)
    · rw [h₁ n₂ hgt]
      exact hlt₂

private lemma lexLe_trans {f g h : SurrealSeries} (hfg : LexLe f g) (hgh : LexLe g h) :
    LexLe f h := by
  rcases hfg with rfl | hfg
  · exact hgh
  · rcases hgh with rfl | hgh
    · exact Or.inr hfg
    · exact Or.inr (lexLt_trans hfg hgh)

private lemma not_lexLe_of_lexLt {f g : SurrealSeries} (hfg : LexLt f g) : ¬ LexLe g f := by
  rintro (h | hgf)
  · rw [h] at hfg; exact lexLt_irrefl _ hfg
  · exact lexLt_asymm hfg hgf

private lemma lexLt_total {f g : SurrealSeries} (hne : f ≠ g) : LexLt f g ∨ LexLt g f := by
  classical
  have hex : ∃ n : ℕ, f n ≠ g n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hspec : f n ≠ g n := Nat.find_spec hex
  have hmin : ∀ k < n, f k = g k := by
    intro k hk
    by_contra hk'
    exact Nat.find_min hex hk hk'
  rcases lt_or_gt_of_ne hspec with hlt | hgt
  · exact Or.inl ⟨n, hmin, hlt⟩
  · exact Or.inr ⟨n, fun k hk => (hmin k hk).symm, hgt⟩

private lemma lexLt_add_left {f g : SurrealSeries} (h : SurrealSeries) (hfg : LexLt f g) :
    LexLt (h + f) (h + g) := by
  rcases hfg with ⟨n, heq, hlt⟩
  refine ⟨n, ?_, ?_⟩
  · intro k hk
    simp [Pi.add_apply, heq k hk]
  · simp [Pi.add_apply, hlt]

private lemma lexLe_add_left {f g : SurrealSeries} (h : SurrealSeries) (hfg : LexLe f g) :
    LexLe (h + f) (h + g) := by
  rcases hfg with rfl | hfg
  · exact Or.inl rfl
  · exact Or.inr (lexLt_add_left h hfg)

private lemma lexLt_neg {f g : SurrealSeries} (hfg : LexLt f g) : LexLt (-g) (-f) := by
  rcases hfg with ⟨n, heq, hlt⟩
  refine ⟨n, ?_, ?_⟩
  · intro k hk
    simp [Pi.neg_apply, heq k hk]
  · simp [Pi.neg_apply, hlt]

private lemma lexLe_neg {f g : SurrealSeries} (hfg : LexLe f g) : LexLe (-g) (-f) := by
  rcases hfg with rfl | hfg
  · exact Or.inl rfl
  · exact Or.inr (lexLt_neg hfg)

private lemma lexLt_smul_of_pos {f g : SurrealSeries} {r : ℝ} (hr : 0 < r) (hfg : LexLt f g) :
    LexLt (r • f) (r • g) := by
  rcases hfg with ⟨n, heq, hlt⟩
  refine ⟨n, ?_, ?_⟩
  · intro k hk
    simp [Pi.smul_apply, heq k hk]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hlt hr

private lemma lexLe_smul_of_pos {f g : SurrealSeries} {r : ℝ} (hr : 0 < r) (hfg : LexLe f g) :
    LexLe (r • f) (r • g) := by
  rcases hfg with rfl | hfg
  · exact Or.inl rfl
  · exact Or.inr (lexLt_smul_of_pos hr hfg)

private lemma lexLt_smul_iff_of_pos {v : SurrealSeries} (hv : LexLt 0 v) {r s : ℝ} :
    LexLt (r • v) (s • v) ↔ r < s := by
  constructor
  · intro h
    by_contra hns
    push Not at hns
    rcases eq_or_lt_of_le hns with rfl | hlt
    · exact lexLt_irrefl _ h
    · have hpos : 0 < r - s := sub_pos.mpr hlt
      have h1 : LexLt (0 : SurrealSeries) ((r - s) • v) := by
        simpa using lexLt_smul_of_pos hpos hv
      have h2 : LexLt (s • v) (r • v) := by
        have := lexLt_add_left (s • v) h1
        have hadd : s • v + (r - s) • v = r • v := by
          ext n; simp [Pi.add_apply, Pi.smul_apply]; ring
        simpa [hadd] using this
      exact lexLt_asymm h h2
  · intro hlt
    have hpos : 0 < s - r := sub_pos.mpr hlt
    have h1 : LexLt (0 : SurrealSeries) ((s - r) • v) := by
      simpa using lexLt_smul_of_pos hpos hv
    have := lexLt_add_left (r • v) h1
    have hadd : r • v + (s - r) • v = s • v := by
      ext n; simp [Pi.add_apply, Pi.smul_apply]; ring
    simpa [hadd] using this

private lemma lexLe_smul_iff_of_pos {v : SurrealSeries} (hv : LexLt 0 v) {r s : ℝ} :
    LexLe (r • v) (s • v) ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hns
    push Not at hns
    have hlt : LexLt (s • v) (r • v) := (lexLt_smul_iff_of_pos hv).mpr hns
    exact not_lexLe_of_lexLt hlt h
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ((lexLt_smul_iff_of_pos hv).mpr hlt)

/-! ### Section 2: `realLine v` is maximally Archimedean and isomorphic to `ℝ` -/

private lemma realLine_neg (v : SurrealSeries) : realLine (-v) = realLine v := by
  ext x
  simp only [realLine, AddSubgroup.mem_mk]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by ext n; simp⟩
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by ext n; simp⟩

private lemma realLine_isArchimedean_of_pos {v : SurrealSeries} (hv : LexLt 0 v) :
    IsArchimedeanSubgroup (realLine v) := by
  rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ hx
  have hr : 0 < r := by
    have h0 : (0 : SurrealSeries) = (0 : ℝ) • v := by ext n; simp
    rw [h0] at hx
    exact (lexLt_smul_iff_of_pos hv).mp hx
  obtain ⟨n, hn⟩ := exists_nat_gt (s / r)
  refine ⟨n, ?_⟩
  have hns : s ≤ (n : ℝ) * r := by
    have := (div_lt_iff₀ hr).mp hn
    linarith
  have hsmul : n • (r • v) = ((n : ℝ) * r) • v := by
    ext k
    simp [Pi.smul_apply, nsmul_eq_mul, mul_assoc]
  rw [hsmul]
  exact (lexLe_smul_iff_of_pos hv).mpr hns

lemma realLine_isMaxArchimedean_of_pos {v : SurrealSeries} (hv : LexLt 0 v) :
    IsMaxArchimedean (realLine v) := by
  refine ⟨realLine_isArchimedean_of_pos hv, ?_⟩
  intro K hK hle
  apply le_antisymm _ hle
  intro w hw
  have hvK : v ∈ K := hle ⟨1, by ext n; simp⟩
  let S : Set ℝ := { r : ℝ | LexLe (r • v) w }
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm⟩ := hK v hvK (-w) (K.neg_mem hw) hv
    refine ⟨-(m : ℝ), ?_⟩
    have hneg : LexLe (-(m • v)) (-(-w)) := lexLe_neg hm
    have h1 : -(m • v) = (-(m : ℝ)) • v := by
      ext k; simp [Pi.smul_apply, nsmul_eq_mul]
    rw [h1, neg_neg] at hneg
    exact hneg
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ := hK v hvK w hw hv
    refine ⟨(M : ℝ), ?_⟩
    intro r hr
    have hM' : LexLe w ((M : ℝ) • v) := by
      have h1 : M • v = (M : ℝ) • v := by ext k; simp [Pi.smul_apply, nsmul_eq_mul]
      simpa [h1] using hM
    exact (lexLe_smul_iff_of_pos hv).mp (lexLe_trans hr hM')
  let r₀ : ℝ := sSup S
  let u : SurrealSeries := w - r₀ • v
  have huK : u ∈ K := K.sub_mem hw (hle ⟨r₀, rfl⟩)
  by_cases hu0 : u = 0
  · refine ⟨r₀, ?_⟩
    exact sub_eq_zero.mp hu0
  · exfalso
    rcases lexLt_total hu0 with hu_neg | hu_pos
    · have hneg_pos : LexLt 0 (-u) := by
        simpa using lexLt_neg hu_neg
      obtain ⟨n, hn⟩ := hK (-u) (K.neg_mem huK) v hvK hneg_pos
      have hn0 : n ≠ 0 := by
        intro h0
        subst h0
        simp only [zero_nsmul] at hn
        exact not_lexLe_of_lexLt hv hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have hscale : LexLe ((n : ℝ)⁻¹ • v) (-u) := by
        have h1 : n • (-u) = (n : ℝ) • (-u) := by ext k; simp [Pi.smul_apply, nsmul_eq_mul]
        rw [h1] at hn
        have h2 := lexLe_smul_of_pos hinv_pos hn
        have h3 : (n : ℝ)⁻¹ • ((n : ℝ) • (-u)) = -u := by
          ext k; simp [Pi.smul_apply, inv_mul_cancel_left₀ (ne_of_gt hn_pos)]
        rw [h3] at h2
        exact h2
      have hw_le : LexLe w ((r₀ - (n : ℝ)⁻¹) • v) := by
        have h2 := lexLe_add_left (w - (n : ℝ)⁻¹ • v) hscale
        have hL : w - (n : ℝ)⁻¹ • v + (n : ℝ)⁻¹ • v = w := by
          ext k; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        have hR : w - (n : ℝ)⁻¹ • v + (-u) = (r₀ - (n : ℝ)⁻¹) • v := by
          ext k; simp [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        simpa [hL, hR] using h2
      have hr0_le : r₀ ≤ r₀ - (n : ℝ)⁻¹ := by
        apply csSup_le hS_ne
        intro r hr
        exact (lexLe_smul_iff_of_pos hv).mp (lexLe_trans hr hw_le)
      linarith
    · obtain ⟨n, hn⟩ := hK u huK v hvK hu_pos
      have hn0 : n ≠ 0 := by
        intro h0
        subst h0
        simp only [zero_nsmul] at hn
        exact not_lexLe_of_lexLt hv hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have hscale : LexLe ((n : ℝ)⁻¹ • v) u := by
        have h1 : n • u = (n : ℝ) • u := by ext k; simp [Pi.smul_apply, nsmul_eq_mul]
        rw [h1] at hn
        have h2 := lexLe_smul_of_pos hinv_pos hn
        have h3 : (n : ℝ)⁻¹ • ((n : ℝ) • u) = u := by
          ext k; simp [Pi.smul_apply, inv_mul_cancel_left₀ (ne_of_gt hn_pos)]
        simpa [h3] using h2
      have hmem : r₀ + (n : ℝ)⁻¹ ∈ S := by
        have h2 := lexLe_add_left (r₀ • v) hscale
        have hL : r₀ • v + (n : ℝ)⁻¹ • v = (r₀ + (n : ℝ)⁻¹) • v := by
          ext k; simp [Pi.add_apply, Pi.smul_apply]; ring
        have hR : r₀ • v + u = w := by
          ext k; simp [u, Pi.add_apply, Pi.sub_apply]
        simpa [S, hL, hR] using h2
      have hle_sup : r₀ + (n : ℝ)⁻¹ ≤ r₀ := le_csSup hS_bdd hmem
      linarith

lemma realLine_isMaxArchimedean {v : SurrealSeries} (hv : v ≠ 0) :
    IsMaxArchimedean (realLine v) := by
  rcases lexLt_total hv with hneg | hpos
  · rw [← realLine_neg]
    exact realLine_isMaxArchimedean_of_pos (by simpa using lexLt_neg hneg)
  · exact realLine_isMaxArchimedean_of_pos hpos

lemma realLine_addEquiv_real {v : SurrealSeries} (hv : v ≠ 0) :
    Nonempty (realLine v ≃+ ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, v k ≠ 0 := Function.ne_iff.mp hv
  refine ⟨{
    toFun := fun x => x.val k / v k
    invFun := fun r => ⟨r • v, ⟨r, rfl⟩⟩
    left_inv := by
      rintro ⟨x, ⟨r, rfl⟩⟩
      ext n
      simp [Pi.smul_apply, mul_div_cancel_right₀ r hk]
    right_inv := by
      intro r
      simp [Pi.smul_apply, mul_div_cancel_right₀ r hk]
    map_add' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp [Pi.add_apply, add_div]
  }⟩

/-! ### Section 3: `twistedArch ψ` is maximally Archimedean, isomorphic to `ℝ`, and injective -/

private lemma twistedArch_isArchimedean (ψ : ℝ →+ ℝ) :
    IsArchimedeanSubgroup (twistedArch ψ) := by
  rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ hx
  have hr : 0 < r := by
    by_contra hnr
    push Not at hnr
    rcases eq_or_lt_of_le hnr with rfl | hlt
    · have h0 : (fun n : ℕ => if n = 0 then (0 : ℝ) else if n = 1 then ψ 0 else 0) = 0 := by
        ext n; rcases n with _ | _ | n <;> simp
      rw [h0] at hx
      exact lexLt_irrefl 0 hx
    · have hneg : LexLt (fun n : ℕ => if n = 0 then r else if n = 1 then ψ r else 0) 0 :=
        ⟨0, fun k hk => (Nat.not_lt_zero k hk).elim, by simpa using hlt⟩
      exact lexLt_asymm hx hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (s / r)
  refine ⟨n, Or.inr ⟨0, fun k hk => (Nat.not_lt_zero k hk).elim, ?_⟩⟩
  have hns : s < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
  simpa [nsmul_eq_mul] using hns

lemma twistedArch_isMaxArchimedean (ψ : ℝ →+ ℝ) :
    IsMaxArchimedean (twistedArch ψ) := by
  refine ⟨twistedArch_isArchimedean ψ, ?_⟩
  intro K hK hle
  apply le_antisymm _ hle
  intro w hw
  let r : ℝ := w 0
  let x : SurrealSeries := fun n => if n = 0 then r else if n = 1 then ψ r else 0
  have hxK : x ∈ K := hle ⟨r, rfl⟩
  let u : SurrealSeries := w - x
  have huK : u ∈ K := K.sub_mem hw hxK
  have hu0_coord : u 0 = 0 := by simp [u, x, r]
  by_cases hu0 : u = 0
  · refine ⟨r, ?_⟩
    exact sub_eq_zero.mp hu0
  · exfalso
    let e : SurrealSeries := fun n => if n = 0 then 1 else if n = 1 then ψ 1 else 0
    have heK : e ∈ K := hle ⟨1, rfl⟩
    have absurd_of_pos : ∀ z ∈ K, LexLt 0 z → z 0 = 0 → False := by
      intro z hzK hzpos hz0
      obtain ⟨n, hn⟩ := hK z hzK e heK hzpos
      have hlt : LexLt (n • z) e := by
        refine ⟨0, fun k hk => (Nat.not_lt_zero k hk).elim, ?_⟩
        simp [e, hz0]
      exact not_lexLe_of_lexLt hlt hn
    rcases lexLt_total hu0 with hneg | hpos
    · exact absurd_of_pos (-u) (K.neg_mem huK) (by simpa using lexLt_neg hneg) (by simp [hu0_coord])
    · exact absurd_of_pos u huK hpos hu0_coord

lemma twistedArch_addEquiv_real (ψ : ℝ →+ ℝ) :
    Nonempty (twistedArch ψ ≃+ ℝ) := by
  refine ⟨{
    toFun := fun x => x.val 0
    invFun := fun r => ⟨fun n => if n = 0 then r else if n = 1 then ψ r else 0, ⟨r, rfl⟩⟩
    left_inv := by
      rintro ⟨x, ⟨r, rfl⟩⟩
      ext n
      rcases n with _ | _ | n <;> simp
    right_inv := by
      intro r
      simp
    map_add' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp [Pi.add_apply]
  }⟩

lemma twistedArch_injective : Function.Injective twistedArch := by
  intro ψ₁ ψ₂ heq
  ext r
  let x : SurrealSeries := fun n => if n = 0 then r else if n = 1 then ψ₁ r else 0
  have hx : x ∈ twistedArch ψ₂ := by
    rw [← heq]
    exact ⟨r, rfl⟩
  rcases hx with ⟨s, hs⟩
  have h0 : r = s := by
    have := congrFun hs 0
    simpa [x] using this
  have h1 : ψ₁ r = ψ₂ s := by
    have := congrFun hs 1
    simpa [x] using this
  rw [h1, h0]

/-! ### Section 4: Strictness of monomial direct sum -/

lemma monomial_direct_sum_strict :
    ∃ g : SurrealSeries, ∀ f : ℕ →₀ ℝ, (fun n => f n) ≠ g := by
  refine ⟨fun _ => (1 : ℝ), ?_⟩
  intro f hfg
  let m : ℕ := f.support.sup id + 1
  have hm_not : m ∉ f.support := by
    intro hm
    have hle : m ≤ f.support.sup id := Finset.le_sup (f := id) hm
    omega
  have hfm : f m = 0 := Finsupp.notMem_support_iff.mp hm_not
  have h1 : f m = 1 := congrFun hfg m
  linarith

/-! ### Section 5: Cardinality and rank calculations -/

private lemma mk_surrealSeries : #SurrealSeries = 𝔠 := by
  change #(ℕ → ℝ) = 𝔠
  rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id, Cardinal.continuum_power_aleph0]

private lemma mk_realLineSubgroup : #RealLineSubgroup = 𝔠 := by
  apply le_antisymm
  · have hsurj : Function.Surjective
        (fun v : { v : SurrealSeries // v ≠ 0 } =>
          (⟨realLine v.val, ⟨v.val, v.property, rfl⟩⟩ : RealLineSubgroup)) := by
      rintro ⟨H, ⟨v, hv, rfl⟩⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    calc
      #RealLineSubgroup ≤ #{ v : SurrealSeries // v ≠ 0 } := Cardinal.mk_le_of_surjective hsurj
      _ ≤ #SurrealSeries := Cardinal.mk_subtype_le _
      _ = 𝔠 := mk_surrealSeries
  · let emb : ℝ → RealLineSubgroup := fun r =>
      ⟨realLine (fun n => if n = 0 then 1 else if n = 1 then r else 0),
        ⟨fun n => if n = 0 then 1 else if n = 1 then r else 0,
          by intro h; have := congrFun h 0; norm_num at this, rfl⟩⟩
    have hinj : Function.Injective emb := by
      intro r₁ r₂ h
      have hset : realLine (fun n => if n = 0 then 1 else if n = 1 then r₁ else 0) =
          realLine (fun n => if n = 0 then 1 else if n = 1 then r₂ else 0) :=
        congrArg Subtype.val h
      have hmem : (fun n : ℕ => if n = 0 then (1 : ℝ) else if n = 1 then r₁ else 0) ∈
          realLine (fun n => if n = 0 then 1 else if n = 1 then r₂ else 0) := by
        rw [← hset]
        exact ⟨1, by ext n; simp⟩
      rcases hmem with ⟨c, hc⟩
      have hc0 : (1 : ℝ) = c * 1 := by
        have := congrFun hc 0
        simpa using this
      have hc1 : r₁ = c * r₂ := by
        have := congrFun hc 1
        simpa using this
      have hc_eq : c = 1 := by linarith
      rw [hc_eq, one_mul] at hc1
      exact hc1
    calc
      𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #RealLineSubgroup := Cardinal.mk_le_of_injective hinj

private lemma rank_real_over_rat : Module.rank ℚ ℝ = 𝔠 := by
  let B := Module.Free.chooseBasis ℚ ℝ
  have hB : #(Module.Free.ChooseBasisIndex ℚ ℝ) = Module.rank ℚ ℝ := B.mk_eq_rank''
  have hne : Nonempty (Module.Free.ChooseBasisIndex ℚ ℝ) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h1 : B.repr (1 : ℝ) = 0 := by ext i; exact IsEmpty.elim inferInstance i
    have : (1 : ℝ) = 0 := B.repr.injective (by rw [h1, map_zero])
    exact one_ne_zero this
  have hmk : #ℝ = max #(Module.Free.ChooseBasisIndex ℚ ℝ) #ℚ := by
    rw [Cardinal.mk_congr B.repr.toEquiv, Cardinal.mk_finsupp_of_infinite']
  rw [Cardinal.mk_real, Cardinal.mk_eq_aleph0 ℚ, hB] at hmk
  have hlt : ℵ₀ < 𝔠 := Cardinal.aleph0_lt_continuum
  by_contra hne_c
  rcases lt_or_gt_of_ne hne_c with hlt_r | hgt_r
  · have hmax : max (Module.rank ℚ ℝ) ℵ₀ < 𝔠 := max_lt hlt_r hlt
    exact (ne_of_lt hmax) hmk.symm
  · have hmax : max (Module.rank ℚ ℝ) ℵ₀ = Module.rank ℚ ℝ := max_eq_left (le_of_lt (hlt.trans hgt_r))
    rw [hmax] at hmk
    exact hne_c hmk.symm

private lemma rank_surrealSeries_over_rat : Module.rank ℚ SurrealSeries = 𝔠 := by
  apply le_antisymm
  · let B := Module.Free.chooseBasis ℚ SurrealSeries
    calc
      Module.rank ℚ SurrealSeries = #(Module.Free.ChooseBasisIndex ℚ SurrealSeries) :=
        B.mk_eq_rank''.symm
      _ ≤ #SurrealSeries := Cardinal.mk_le_of_injective B.injective
      _ = 𝔠 := mk_surrealSeries
  · let f : ℝ →ₗ[ℚ] SurrealSeries :=
      { toFun := fun r _ => r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := by
      intro r₁ r₂ h
      exact congrFun h 0
    calc
      𝔠 = Module.rank ℚ ℝ := rank_real_over_rat.symm
      _ ≤ Module.rank ℚ SurrealSeries := LinearMap.rank_le_of_injective f hf

lemma monomial_direct_sum_iso : Nonempty ((ℕ →₀ ℝ) ≃+ SurrealSeries) := by
  have hrank : Module.rank ℚ (ℕ →₀ ℝ) = Module.rank ℚ SurrealSeries := by
    rw [rank_finsupp', Cardinal.mk_nat, rank_real_over_rat, rank_surrealSeries_over_rat]
    rw [Cardinal.mul_eq_max (le_refl ℵ₀) (le_of_lt Cardinal.aleph0_lt_continuum)]
    exact max_eq_right (le_of_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hrank
  exact ⟨e.toAddEquiv⟩

lemma realLine_direct_sum_iso : Nonempty ((RealLineSubgroup →₀ ℝ) ≃+ SurrealSeries) := by
  have hrank : Module.rank ℝ (RealLineSubgroup →₀ ℝ) = Module.rank ℝ SurrealSeries := by
    rw [rank_finsupp_self', mk_realLineSubgroup]
    change 𝔠 = Module.rank ℝ (ℕ → ℝ)
    rw [rank_fun_infinite]
    exact mk_surrealSeries.symm
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hrank
  exact ⟨e.toAddEquiv⟩

private lemma two_power_continuum_le_maxArch : (2 : Cardinal) ^ 𝔠 ≤ #MaxArchSubgroup := by
  let B := Module.Free.chooseBasis ℚ ℝ
  have hB : #(Module.Free.ChooseBasisIndex ℚ ℝ) = 𝔠 := by
    rw [B.mk_eq_rank'', rank_real_over_rat]
  let f1 : (Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) → (ℝ →ₗ[ℚ] ℝ) := fun g => B.constr ℚ g
  have hf1 : Function.Injective f1 := by
    intro g₁ g₂ h
    ext i
    have := LinearMap.congr_fun h (B i)
    simpa [f1, Module.Basis.constr_basis] using this
  let f2 : (ℝ →ₗ[ℚ] ℝ) → (ℝ →+ ℝ) := LinearMap.toAddMonoidHom
  have hf2 : Function.Injective f2 := by
    intro φ₁ φ₂ h
    ext r
    exact DFunLike.congr_fun h r
  let f3 : (ℝ →+ ℝ) → MaxArchSubgroup := fun ψ => ⟨twistedArch ψ, twistedArch_isMaxArchimedean ψ⟩
  have hf3 : Function.Injective f3 := by
    intro ψ₁ ψ₂ h
    exact twistedArch_injective (congrArg Subtype.val h)
  have h2le : (2 : Cardinal) ≤ 𝔠 := by
    calc
      (2 : Cardinal) ≤ ℵ₀ := le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))
      _ ≤ 𝔠 := le_of_lt Cardinal.aleph0_lt_continuum
  calc
    (2 : Cardinal) ^ 𝔠 ≤ 𝔠 ^ 𝔠 := Cardinal.power_le_power_right h2le
    _ = #(Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_real, hB, Cardinal.lift_id]
    _ ≤ #(ℝ →ₗ[ℚ] ℝ) := Cardinal.mk_le_of_injective hf1
    _ ≤ #(ℝ →+ ℝ) := Cardinal.mk_le_of_injective hf2
    _ ≤ #MaxArchSubgroup := Cardinal.mk_le_of_injective hf3

lemma maxArch_direct_sum_not_iso :
    IsEmpty ((MaxArchSubgroup →₀ ℝ) ≃+ SurrealSeries) := by
  refine ⟨fun e => ?_⟩
  have hinj : Function.Injective (fun H : MaxArchSubgroup => Finsupp.single H (1 : ℝ)) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcard : (2 : Cardinal) ^ 𝔠 ≤ 𝔠 := by
    calc
      (2 : Cardinal) ^ 𝔠 ≤ #MaxArchSubgroup := two_power_continuum_le_maxArch
      _ ≤ #(MaxArchSubgroup →₀ ℝ) := Cardinal.mk_le_of_injective hinj
      _ = #SurrealSeries := Cardinal.mk_congr e.toEquiv
      _ = 𝔠 := mk_surrealSeries
  exact not_lt_of_ge hcard (Cardinal.cantor 𝔠)

lemma realLine_direct_prod_not_iso :
    IsEmpty ((RealLineSubgroup → ℝ) ≃+ SurrealSeries) := by
  refine ⟨fun e => ?_⟩
  have h2le : (2 : Cardinal) ≤ 𝔠 := by
    calc
      (2 : Cardinal) ≤ ℵ₀ := le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))
      _ ≤ 𝔠 := le_of_lt Cardinal.aleph0_lt_continuum
  have hcard : (2 : Cardinal) ^ 𝔠 ≤ 𝔠 := by
    calc
      (2 : Cardinal) ^ 𝔠 ≤ 𝔠 ^ 𝔠 := Cardinal.power_le_power_right h2le
      _ = #(RealLineSubgroup → ℝ) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_real, mk_realLineSubgroup, Cardinal.lift_id]
      _ = #SurrealSeries := Cardinal.mk_congr e.toEquiv
      _ = 𝔠 := mk_surrealSeries
  exact not_lt_of_ge hcard (Cardinal.cantor 𝔠)

lemma maxArch_direct_prod_not_iso :
    IsEmpty ((MaxArchSubgroup → ℝ) ≃+ SurrealSeries) := by
  refine ⟨fun e => ?_⟩
  classical
  have hinj : Function.Injective (fun H : MaxArchSubgroup =>
      fun H' : MaxArchSubgroup => if H' = H then (1 : ℝ) else 0) := by
    intro H₁ H₂ h
    by_contra hne
    have := congrFun h H₁
    simp [hne] at this
  have hcard : (2 : Cardinal) ^ 𝔠 ≤ 𝔠 := by
    calc
      (2 : Cardinal) ^ 𝔠 ≤ #MaxArchSubgroup := two_power_continuum_le_maxArch
      _ ≤ #(MaxArchSubgroup → ℝ) := Cardinal.mk_le_of_injective hinj
      _ = #SurrealSeries := Cardinal.mk_congr e.toEquiv
      _ = 𝔠 := mk_surrealSeries
  exact not_lt_of_ge hcard (Cardinal.cantor 𝔠)

/-! ### Section 6: Main theorem -/

end OMA.P_mo_140732

theorem OMA.solution : type_of% @OMA.S_mo_140732.main :=
  ⟨fun _ hv => ⟨OMA.P_mo_140732.realLine_isMaxArchimedean hv, OMA.P_mo_140732.realLine_addEquiv_real hv⟩,
   fun ψ => ⟨OMA.P_mo_140732.twistedArch_isMaxArchimedean ψ, OMA.P_mo_140732.twistedArch_addEquiv_real ψ⟩,
   OMA.P_mo_140732.twistedArch_injective,
   OMA.P_mo_140732.monomial_direct_sum_strict,
   OMA.P_mo_140732.monomial_direct_sum_iso,
   OMA.P_mo_140732.realLine_direct_sum_iso,
   OMA.P_mo_140732.maxArch_direct_sum_not_iso,
   OMA.P_mo_140732.realLine_direct_prod_not_iso,
   OMA.P_mo_140732.maxArch_direct_prod_not_iso⟩
