import OMAStatements.S_mo_140732
import Mathlib

open OMA.S_mo_140732
open Cardinal

namespace OMA.P_mo_140732

lemma firstNZ (x : SurrealSeries) (hx : x ≠ 0) :
    ∃ i : ℕ, (∀ k < i, x k = 0) ∧ x i ≠ 0 := by
  classical
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact ⟨Nat.find h, fun k hk => not_not.mp (Nat.find_min h hk), Nat.find_spec h⟩

lemma clash (H : AddSubgroup SurrealSeries) (ha : IsArchimedeanSubgroup H)
    (x y : SurrealSeries) (hx : x ∈ H) (hy : y ∈ H) (i j : ℕ)
    (hi : ∀ k < i, x k = 0) (hj : ∀ k < j, y k = 0)
    (hxi : 0 < x i) (hyj : 0 < y j) (hij : j < i) : False := by
  obtain ⟨m, hm⟩ := ha x hx y hy ⟨i, fun k hk => (hi k hk).symm, hxi⟩
  have hz : ∀ k ≤ j, (m • x) k = 0 := by
    intro k hk
    simp [hi k (lt_of_le_of_lt hk hij)]
  rcases hm with e | ⟨l, hl, hlt⟩
  · have := congrFun e j
    rw [hz j le_rfl] at this
    linarith
  · rcases lt_trichotomy l j with h | h | h
    · rw [hj l h, hz l h.le] at hlt
      exact lt_irrefl _ hlt
    · subst l
      rw [hz j le_rfl] at hlt
      linarith
    · have := hl j h
      rw [hz j le_rfl] at this
      linarith

lemma graphMax (H : AddSubgroup SurrealSeries) (i : ℕ)
    (hp : ∀ x ∈ H, ∀ k < i, x k = 0)
    (he : Function.Bijective (fun x : H => (x : SurrealSeries) i)) :
    IsMaxArchimedean H ∧ Nonempty (H ≃+ ℝ) := by
  classical
  let ev : H →+ ℝ := { toFun := fun x => x.val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨?_, ?_⟩, ⟨AddEquiv.ofBijective ev he⟩⟩
  · intro x hx y hy hl
    obtain ⟨j, hj, hpos⟩ := hl
    have hxi : 0 < x i := by
      rcases lt_trichotomy j i with h | h | h
      · simpa [hp x hx j h] using hpos
      · simpa [h] using hpos
      · have hz : (⟨x,hx⟩ : H) = 0 := he.1 (by simpa using (hj i h).symm)
        have hh := congrArg (fun z : H => z.val j) hz
        simp at hh
        simp [hh] at hpos
    obtain ⟨m, hm⟩ := exists_nat_gt (y i / x i)
    exact ⟨m, Or.inr ⟨i, fun k hk => by simp [hp x hx k hk, hp y hy k hk],
      by simpa [nsmul_eq_mul] using (div_lt_iff₀ hxi).mp hm⟩⟩
  · intro K ha hHK
    apply le_antisymm _ hHK
    intro x hx
    obtain ⟨a, ea⟩ := he.2 (x i)
    obtain ⟨b, eb⟩ := he.2 1
    have hb : (b : SurrealSeries) ∈ K := hHK b.property
    have hz : x - a.val ∈ K := K.sub_mem hx (hHK a.property)
    have hn : (x - a.val) i = 0 := by simp [sub_apply, ea]
    by_cases h : x - a.val = 0
    · simpa [sub_eq_zero.mp h] using a.property
    exfalso
    obtain ⟨j, hj, hjne⟩ := firstNZ _ h
    have hij : j ≠ i := by rintro rfl; exact hjne hn
    have bpos : 0 < b.val i := by change b.val i = 1 at eb; rw [eb]; norm_num
    have bp := hp _ b.property
    have bad (z : SurrealSeries) (hz : z ∈ K) (hpre : ∀ k < j, z k = 0)
        (hpos : 0 < z j) : False := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact clash K ha b.val z hb hz i j bp hpre bpos hpos h
      · exact clash K ha z b.val hz hb j i hpre bp hpos bpos h
    rcases lt_or_gt_of_ne hjne with hneg | hpos
    · exact bad (-(x - a.val)) (K.neg_mem hz) (by intro k hk; change -( (x - a.val) k) = 0; rw [hj k hk, neg_zero]) (by change 0 < -((x - a.val) j); linarith)
    · exact bad _ hz hj hpos

lemma lineMax (v : SurrealSeries) (hv : v ≠ 0) :
    IsMaxArchimedean (realLine v) ∧ Nonempty (realLine v ≃+ ℝ) := by
  obtain ⟨i, hi, hn⟩ := firstNZ v hv
  apply graphMax _ i
  · rintro x ⟨r, rfl⟩ k hk
    simp [hi k hk]
  · constructor
    · rintro ⟨x, r, rfl⟩ ⟨y, s, rfl⟩ h
      change r * v i = s * v i at h
      have : r = s := (mul_left_inj' hn).mp h
      subst s
      rfl
    · intro r
      exact ⟨⟨(r / v i) • v, r / v i, rfl⟩, by change r / v i * v i = r; field_simp⟩

lemma twistMax (ψ : ℝ →+ ℝ) :
    IsMaxArchimedean (twistedArch ψ) ∧ Nonempty (twistedArch ψ ≃+ ℝ) := by
  apply graphMax _ 0 (by simp)
  constructor
  · rintro ⟨x, r, rfl⟩ ⟨y, s, rfl⟩ h
    have : r = s := by simpa using h
    subst s
    rfl
  · intro r
    exact ⟨⟨_, r, rfl⟩, by simp⟩

lemma twistInj : Function.Injective twistedArch := by
  intro ψ χ h
  ext r
  have hm : (fun n : ℕ => if n = 0 then r else if n = 1 then ψ r else 0) ∈ twistedArch χ := by
    rw [← h]
    exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := hm
  have h₀ := congrFun hs 0
  have h₁ := congrFun hs 1
  simp at h₀ h₁
  simpa [← h₀] using h₁

def slope (r : ℝ) : SurrealSeries := fun n => if n = 0 then 1 else r

lemma slope_ne (r : ℝ) : slope r ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [slope] at this

def lines (r : ℝ) : RealLineSubgroup := ⟨realLine (slope r), slope r, slope_ne r, rfl⟩

lemma linesInj : Function.Injective lines := by
  intro r s h
  have he : realLine (slope r) = realLine (slope s) := congrArg Subtype.val h
  have hm : slope r ∈ realLine (slope s) := he ▸ (show slope r ∈ realLine (slope r) from ⟨1, by simp⟩)
  obtain ⟨a, ha⟩ := hm
  have h₀ := congrFun ha 0
  have h₁ := congrFun ha 1
  simp [slope] at h₀ h₁
  simpa [← h₀] using h₁

lemma seriesCard : #SurrealSeries = 𝔠 := by
  simp [SurrealSeries, mk_arrow, mk_real, continuum_power_aleph0]

lemma lineCard : #RealLineSubgroup = 𝔠 := by
  classical
  apply le_antisymm
  · let f : RealLineSubgroup → SurrealSeries := fun H => Classical.choose H.property
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      change Classical.choose a.property = Classical.choose b.property at h
      rw [(Classical.choose_spec a.property).2, (Classical.choose_spec b.property).2, h]
    exact seriesCard ▸ mk_le_of_injective hf
  · exact mk_real ▸ mk_le_of_injective linesInj

lemma maxCard : 𝔠 < #MaxArchSubgroup := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  have h : #(Module.Free.ChooseBasisIndex ℚ ℝ) = 𝔠 := b.mk_eq_rank''.trans Real.rank_rat_real
  let f : (Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) → MaxArchSubgroup := fun u =>
    ⟨twistedArch (b.constr ℚ u).toAddMonoidHom, (twistMax _).1⟩
  have hf : Function.Injective f := by
    intro u v huv
    have he := twistInj (congrArg Subtype.val huv)
    funext i
    have hh := DFunLike.congr_fun he (b i)
    simpa [f, Module.Basis.constr_basis] using hh
  have hh := mk_le_of_injective hf
  rw [mk_arrow, lift_id, lift_id, h, mk_real] at hh
  exact (cantor' _ (one_lt_aleph0.trans_le aleph0_le_continuum)).trans_le hh

lemma addIso (A : Type) [AddCommGroup A] [Module ℚ A] (h : #A = 𝔠) :
    Nonempty (A ≃+ SurrealSeries) := by
  have hA : Module.rank ℚ A = #A := Module.Free.rank_eq_mk_of_infinite_lt _ _ (by simpa [h] using aleph0_lt_continuum)
  have hS : Module.rank ℚ SurrealSeries = #SurrealSeries := Module.Free.rank_eq_mk_of_infinite_lt _ _ (by rw [lift_id, lift_id, seriesCard]; simpa using aleph0_lt_continuum)
  exact (nonempty_linearEquiv_of_rank_eq (R := ℚ) (hA.trans (h.trans (seriesCard.symm.trans hS.symm)))).map LinearEquiv.toAddEquiv

lemma noIso (A : Type) [AddCommGroup A] (h : 𝔠 < #A) : IsEmpty (A ≃+ SurrealSeries) :=
  ⟨fun e => h.ne (seriesCard.symm.trans (mk_congr e.toEquiv).symm)⟩

lemma prodBig (A : Type) (h : 𝔠 ≤ #A) : 𝔠 < #(A → ℝ) := by
  rw [mk_arrow, lift_id, lift_id, mk_real]
  exact h.trans_lt (cantor' _ (one_lt_aleph0.trans_le aleph0_le_continuum))

end OMA.P_mo_140732

open OMA.P_mo_140732

theorem OMA.solution : type_of% @OMA.S_mo_140732.main := by
  classical
  letI : Nonempty RealLineSubgroup := ⟨lines 0⟩
  refine ⟨lineMax, twistMax, twistInj, ?_, addIso _ ?_, addIso _ ?_, noIso _ ?_,
    noIso _ (prodBig _ lineCard.ge), noIso _ (prodBig _ maxCard.le)⟩
  · refine ⟨fun _ => 1, fun f h => ?_⟩
    have hall : ∀ n : ℕ, n ∈ f.support := by
      intro n
      rw [Finsupp.mem_support_iff, congrFun h n]
      norm_num
    exact (Finset.finite_toSet f.support).not_infinite (Set.infinite_univ.mono (fun n _ => hall n))
  · simp [mk_finsupp_of_infinite', mk_real, aleph0_le_continuum]
  · simp [mk_finsupp_of_infinite', mk_real, lineCard]
  · exact maxCard.trans_le (mk_le_of_injective (Finsupp.single_left_injective (one_ne_zero : (1:ℝ) ≠ 0)))
