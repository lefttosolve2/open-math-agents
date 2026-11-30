import OMAStatements.S_mo_378839
import Mathlib

namespace OMA.P378839
open Filter Topology Set OMA.S_mo_378839

abbrev X : Type := {u : Ultrafilter ℕ // u ≠ hyperfilter ℕ}

lemma pure_ne (n : ℕ) : (pure n : Ultrafilter ℕ) ≠ hyperfilter ℕ := by
  intro h
  have h1 : ({n} : Set ℕ) ∈ (pure n : Ultrafilter ℕ) := by
    simp
  rw [h] at h1
  have h2 : ({n}ᶜ : Set ℕ) ∈ (hyperfilter ℕ) := by
    apply hyperfilter_le_cofinite
    simp
  have := Filter.inter_mem h1 h2
  simp at this

def t (n : ℕ) : X := ⟨pure n, pure_ne n⟩

lemma compact_misses (L : Set X) (hL : IsCompact L) : ∃ n, t (n + 1) ∉ L := by
  have hc : IsCompact (Subtype.val '' L) := hL.image continuous_subtype_val
  have hcl := hc.isClosed
  have hp : hyperfilter ℕ ∉ Subtype.val '' L := by
    rintro ⟨a, _, ha⟩
    exact a.2 ha
  have hn : (Subtype.val '' L)ᶜ ∈ 𝓝 (hyperfilter ℕ) := hcl.isOpen_compl.mem_nhds hp
  have h1 := (Ultrafilter.tendsto_pure_self (hyperfilter ℕ)) hn
  have h2 : ({0}ᶜ : Set ℕ) ∈ hyperfilter ℕ := hyperfilter_le_cofinite (by simp)
  obtain ⟨n, hn1, hn2⟩ := (hyperfilter ℕ).neBot.nonempty_of_mem (inter_mem h1 h2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn2
  exact ⟨m, fun hm => hn1 ⟨t (m + 1), hm, rfl⟩⟩

lemma split (S : Set ℕ) (hS : S.Infinite) :
    ∃ S1 ⊆ S, S1.Infinite ∧ S1 ∉ hyperfilter ℕ := by
  classical
  have hinj : Function.Injective (Nat.nth (· ∈ S)) := Nat.nth_injective hS
  have hmem : ∀ k, Nat.nth (· ∈ S) k ∈ S := fun k => Nat.nth_mem_of_infinite hS k
  by_cases h : range (fun k => Nat.nth (· ∈ S) (2 * k)) ∈ hyperfilter ℕ
  · refine ⟨range (fun k => Nat.nth (· ∈ S) (2 * k + 1)), ?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hmem _
    · exact infinite_range_of_injective (fun a b hab => by have := hinj hab; omega)
    · intro h'
      obtain ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ := (hyperfilter ℕ).neBot.nonempty_of_mem (inter_mem h h')
      have := hinj (hk.trans hj.symm)
      omega
  · refine ⟨range (fun k => Nat.nth (· ∈ S) (2 * k)), ?_, ?_, h⟩
    · rintro _ ⟨k, rfl⟩
      exact hmem _
    · exact infinite_range_of_injective (fun a b hab => by have := hinj hab; omega)

lemma cluster (W : Set (X × OnePoint ℕ)) (hW : IsOpen W)
    (hA : ∀ a : X, (a, (OnePoint.infty : OnePoint ℕ)) ∈ W) :
    {n : ℕ | (t n, (n : OnePoint ℕ)) ∉ W}.Finite := by
  by_contra hinf
  obtain ⟨S1, hS1sub, hS1inf, hS1p⟩ := split _ hinf
  have := hS1inf.cofinite_inf_principal_neBot
  have hu : (Ultrafilter.of (cofinite ⊓ 𝓟 S1) : Filter ℕ) ≤ cofinite ⊓ 𝓟 S1 := Ultrafilter.of_le _
  generalize Ultrafilter.of (cofinite ⊓ 𝓟 S1) = u at hu
  have hS1u : S1 ∈ u := hu (mem_inf_of_right (mem_principal_self _))
  have hne : u ≠ hyperfilter ℕ := fun h => hS1p (h ▸ hS1u)
  have hW' : W ∈ 𝓝 ((⟨u, hne⟩ : X), (OnePoint.infty : OnePoint ℕ)) := hW.mem_nhds (hA _)
  rw [nhds_prod_eq, mem_prod_iff] at hW'
  obtain ⟨V, hV, N, hN, hVN⟩ := hW'
  obtain ⟨V', hV', hV'sub⟩ := mem_nhds_subtype _ _ _ |>.1 hV
  have h1 : pure ⁻¹' V' ∈ (u : Filter ℕ) := Ultrafilter.tendsto_pure_self u hV'
  have h2 : {n : ℕ | (n : OnePoint ℕ) ∈ N} ∈ (u : Filter ℕ) := by
    have ht : Tendsto ((↑) : ℕ → OnePoint ℕ) cofinite (𝓝 OnePoint.infty) := by
      have h0 := @OnePoint.tendsto_coe_infty ℕ _
      rwa [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite] at h0
    exact (hu.trans inf_le_left) (ht hN)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := u.neBot.nonempty_of_mem (inter_mem (inter_mem h1 h2) hS1u)
  exact hS1sub hn3 (hVN ⟨hV'sub hn1, hn2⟩)

lemma mk_axis (a : X) :
    Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ)) (a, OnePoint.infty)
      = Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ)) (t 0, OnePoint.infty) := by
  classical
  apply Quotient.sound
  unfold wedgeRel
  show Function.onFun _ _ _ _
  simp [Function.onFun]

lemma tends : Tendsto (fun n : ℕ =>
      Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
        (t (n + 1), ((n + 1 : ℕ) : OnePoint ℕ))) atTop
      (𝓝 (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ)) (t 0, OnePoint.infty))) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨O, hOs, hO, hbase⟩ := mem_nhds_iff.1 hs
  have hW : IsOpen (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ)) ⁻¹' O) :=
    hO.preimage continuous_quotient_mk'
  have hfin := cluster _ hW (fun a => by
    show Quotient.mk _ (a, OnePoint.infty) ∈ O
    rw [mk_axis]
    exact hbase)
  have h1 : ∀ᶠ n in atTop, (t n, (n : OnePoint ℕ)) ∈
      (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ)) ⁻¹' O) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hfin
  have h2 := (tendsto_add_atTop_nat 1).eventually h1
  filter_upwards [h2] with n hn using hOs hn

end OMA.P378839

open Filter Topology Set OMA.S_mo_378839 OMA.P378839

theorem OMA.solution : type_of% @OMA.S_mo_378839.main := by
  intro H
  obtain ⟨e, he⟩ := H X (OnePoint ℕ) Prop (t 0) OnePoint.infty True
  have hK := tends.isCompact_insert_range
  have hM : IsOpen {g : Based (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
      (t 0, OnePoint.infty)) True | MapsTo g.1 (insert (Quotient.mk (wedgeRel (t 0)
      (OnePoint.infty : OnePoint ℕ)) (t 0, OnePoint.infty)) (range (fun n : ℕ =>
      Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
        (t (n + 1), ((n + 1 : ℕ) : OnePoint ℕ))))) {True}} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_singleton_true).preimage continuous_subtype_val
  have hG : ∀ n : ℕ, Continuous (fun p : X × OnePoint ℕ =>
      ¬ (p.1 = t (n + 1) ∧ p.2 = ((n + 1 : ℕ) : OnePoint ℕ))) := by
    intro n
    rw [continuous_Prop]
    have : {p : X × OnePoint ℕ | ¬ (p.1 = t (n + 1) ∧ p.2 = ((n + 1 : ℕ) : OnePoint ℕ))}
        = {(t (n + 1), ((n + 1 : ℕ) : OnePoint ℕ))}ᶜ := by
      ext ⟨a, b⟩
      simp
    rw [this]
    exact isOpen_compl_singleton
  let G : ℕ → C(X × OnePoint ℕ, Prop) := fun n => ⟨_, hG n⟩
  have hval : ∀ n (a : X), (G n).curry a (OnePoint.infty : OnePoint ℕ) = True := by
    intro n a
    simp [G]
  let Fc : ℕ → C(X, Based (OnePoint.infty : OnePoint ℕ) True) := fun n =>
    ⟨fun a => ⟨(G n).curry a, hval n a⟩, ((G n).curry.continuous).subtype_mk _⟩
  have hne0 : ∀ n, t 0 ≠ t (n + 1) := by
    intro n h
    have := Ultrafilter.pure_injective (congrArg Subtype.val h)
    omega
  have hF0 : ∀ n, Fc n (t 0) = baseMap OnePoint.infty True := by
    intro n
    apply Subtype.ext
    ext b
    simp [Fc, G, baseMap, hne0 n]
  let F : ℕ → Based (t 0) (baseMap (OnePoint.infty : OnePoint ℕ) True) := fun n => ⟨Fc n, hF0 n⟩
  have hl : (comap (fun n => t (n + 1)) (cocompact X)).NeBot := by
    rw [comap_neBot_iff]
    intro V hV
    obtain ⟨L, hL, hLV⟩ := mem_cocompact.1 hV
    obtain ⟨n, hn⟩ := compact_misses L hL
    exact ⟨n, hLV hn⟩
  have hT : Tendsto F (comap (fun n => t (n + 1)) (cocompact X))
      (𝓝 (baseMap (t 0) (baseMap (OnePoint.infty : OnePoint ℕ) True))) := by
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    intro C hC U hU hmaps
    have h1 : ∀ᶠ n in comap (fun n => t (n + 1)) (cocompact X), t (n + 1) ∉ C :=
      (tendsto_comap (f := fun n => t (n + 1))).eventually hC.compl_mem_cocompact
    filter_upwards [h1] with n hn a ha
    have h2 : Fc n a = baseMap OnePoint.infty True := by
      apply Subtype.ext
      ext b
      have : a ≠ t (n + 1) := fun h => hn (h ▸ ha)
      simp [Fc, G, baseMap, this]
    show Fc n a ∈ U
    rw [h2]
    exact hmaps ha
  have hf0 : e (baseMap (t 0) (baseMap (OnePoint.infty : OnePoint ℕ) True)) ∈
      {g : Based (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
      (t 0, OnePoint.infty)) True | MapsTo g.1 (insert (Quotient.mk (wedgeRel (t 0)
      (OnePoint.infty : OnePoint ℕ)) (t 0, OnePoint.infty)) (range (fun n : ℕ =>
      Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
        (t (n + 1), ((n + 1 : ℕ) : OnePoint ℕ))))) {True}} := by
    intro q hq
    rcases hq with rfl | ⟨n, rfl⟩
    · exact (e _).2
    · show _ = True
      rw [he]
      rfl
  have hev := ((e.continuous.tendsto _).comp hT).eventually (hM.mem_nhds hf0)
  obtain ⟨n, hn⟩ := hev.exists
  have h3 : (e (F n)).1 (Quotient.mk (wedgeRel (t 0) (OnePoint.infty : OnePoint ℕ))
      (t (n + 1), ((n + 1 : ℕ) : OnePoint ℕ))) = True := hn (mem_insert_of_mem _ ⟨n, rfl⟩)
  rw [he] at h3
  simp [F, Fc, G] at h3
