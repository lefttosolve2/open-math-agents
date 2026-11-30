import OMAStatements.S_mo_330176
import Mathlib

namespace OMA.X_mo_330176
open TopologicalSpace OMA.S_mo_330176

theorem part1 (R : Type) [CommRing R] [IsNoetherianRing R] : ¬ InfChain (PrimeSpectrum R) := by
  rintro ⟨f, hf⟩
  have hlt : ∀ k, (f (k + 1)).asIdeal < (f k).asIdeal := by
    intro k
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr (hf k).1) ?_
    intro h; exact (hf k).2 (PrimeSpectrum.ext h)
  have key : ∀ k : ℕ, (f k).asIdeal.height + k ≤ (f 0).asIdeal.height := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := Ideal.height_add_one_le_of_lt_of_isPrime (hlt k)
      calc (f (k + 1)).asIdeal.height + ((k + 1 : ℕ) : ℕ∞)
          = ((f (k + 1)).asIdeal.height + 1) + k := by push_cast; ring
        _ ≤ (f k).asIdeal.height + k := by gcongr
        _ ≤ _ := ih
  have hfin : (f 0).asIdeal.height < ⊤ := Ideal.height_lt_top_of_isPrime
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have := key (n + 1)
  rw [← hn] at this
  have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ n := le_trans le_add_self this
  exact absurd (by exact_mod_cast h2) (Nat.not_succ_le_self n)

def X : Type := ℕ∞

noncomputable instance : CompleteLinearOrder X := inferInstanceAs (CompleteLinearOrder ℕ∞)

def toX (a : ℕ∞) : X := a

instance top : TopologicalSpace X where
  IsOpen s := IsUpperSet s ∧ (s.Nonempty → ∃ n : ℕ, toX n ∈ s)
  isOpen_univ := ⟨isUpperSet_univ, fun _ => ⟨0, trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨hs.1.inter ht.1, ?_⟩
    rintro ⟨x, hxs, hxt⟩
    obtain ⟨n, hn⟩ := hs.2 ⟨x, hxs⟩
    obtain ⟨m, hm⟩ := ht.2 ⟨x, hxt⟩
    refine ⟨max n m, hs.1 ?_ hn, ht.1 ?_ hm⟩
    · show ((n : ℕ∞)) ≤ ((max n m : ℕ) : ℕ∞); exact_mod_cast le_max_left n m
    · show ((m : ℕ∞)) ≤ ((max n m : ℕ) : ℕ∞); exact_mod_cast le_max_right n m
  isOpen_sUnion S hS := by
    refine ⟨isUpperSet_sUnion fun s hs => (hS s hs).1, ?_⟩
    rintro ⟨x, s, hs, hx⟩
    obtain ⟨n, hn⟩ := (hS s hs).2 ⟨x, hx⟩
    exact ⟨n, s, hs, hn⟩

theorem isOpen_X (s : Set X) : IsOpen s ↔ IsUpperSet s ∧ (s.Nonempty → ∃ n : ℕ, toX n ∈ s) := Iff.rfl

theorem isOpen_Ici_nat (n : ℕ) : IsOpen (Set.Ici (toX n)) :=
  ⟨isUpperSet_Ici _, fun _ => ⟨n, Set.mem_Ici.mpr le_rfl⟩⟩

theorem spec_iff (x y : X) : x ⤳ y ↔ y ≤ x := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    by_contra hxy
    push Not at hxy
    -- x < y
    have hx : x ≠ ⊤ := ne_top_of_lt hxy
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, toX n = x := ⟨x.toNat, ENat.natCast_toNat hx⟩
    have hU : IsOpen (Set.Ici (toX (n + 1))) := isOpen_Ici_nat (n + 1)
    have hy : y ∈ Set.Ici (toX (n + 1)) := by
      show ((n + 1 : ℕ) : ℕ∞) ≤ y
      have : (n : ℕ∞) < y := hxy
      exact_mod_cast Order.add_one_le_of_lt this
    have := h _ hU hy
    simp only [Set.mem_Ici] at this
    have : ((n + 1 : ℕ) : ℕ∞) ≤ n := this
    exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)
  · intro hyx s hs hy
    exact hs.1 hyx hy

theorem compact_all (s : Set X) : IsCompact s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact isCompact_empty
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ s, ∀ y ∈ s, m ≤ y :=
    ⟨sInf s, csInf_mem (α := ℕ∞) hne, fun y hy => sInf_le hy⟩
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hm)
  refine ⟨{i}, fun y hy => ?_⟩
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  exact (hU i).1 (hmin y hy) hi

instance : NoetherianSpace X := noetherianSpace_iff_isCompact.mpr compact_all

instance : T0Space X := by
  rw [t0Space_iff_inseparable]
  intro x y h
  rw [inseparable_iff_specializes_and] at h
  exact le_antisymm ((spec_iff _ _).mp h.2) ((spec_iff _ _).mp h.1)

instance : CompactSpace X := ⟨compact_all _⟩

instance : QuasiSeparatedSpace X := ⟨fun U V _ _ _ _ => compact_all _⟩

theorem closed_lower (S : Set X) (hS : IsClosed S) : IsLowerSet S := by
  have := (isOpen_compl_iff.mpr hS).1
  exact isUpperSet_compl.mp this

theorem sSup_mem_closed (S : Set X) (hne : S.Nonempty) (hS : IsClosed S) : sSup S ∈ S := by
  by_cases htop : (⊤ : X) ∈ S
  · have : sSup S = ⊤ := top_unique (le_sSup htop)
    rw [this]; exact htop
  · have ho := (isOpen_compl_iff.mpr hS).2 ⟨⊤, htop⟩
    obtain ⟨n, hn⟩ := ho
    have hbd : ∀ y ∈ S, y ≤ toX n := by
      intro y hy
      by_contra hlt
      push Not at hlt
      exact hn (closed_lower S hS hlt.le hy)
    have hlt : sSup S < ⊤ := lt_of_le_of_lt (sSup_le hbd) (ENat.natCast_lt_top n)
    exact Set.Nonempty.csSup_mem hne (ENat.finite_of_sSup_lt_top (s := S) hlt)

instance : QuasiSober X := by
  constructor
  intro S hS hC
  refine ⟨sSup S, ?_⟩
  have hg := sSup_mem_closed S hS.nonempty hC
  show closure {sSup S} = S
  ext y
  rw [← specializes_iff_mem_closure, spec_iff]
  constructor
  · intro hy; exact closed_lower S hC hy hg
  · intro hy; exact le_sSup hy

instance : SpectralSpace X where

theorem infChain_X : InfChain X := by
  refine ⟨fun k => toX k, fun k => ⟨(spec_iff _ _).mpr ?_, ?_⟩⟩
  · show (k : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞); exact_mod_cast Nat.le_succ k
  · intro h
    have : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) := h
    exact absurd (by exact_mod_cast this) (Nat.succ_ne_self k)

theorem no_homeo (R : Type) [CommRing R] [IsNoetherianRing R] : IsEmpty (PrimeSpectrum R ≃ₜ X) := by
  constructor
  intro h
  obtain ⟨f, hf⟩ := infChain_X
  apply part1 R
  refine ⟨fun k => h.symm (f k), fun k => ⟨(hf k).1.map h.symm.continuous, ?_⟩⟩
  intro he
  exact (hf k).2 (h.symm.injective he)

end OMA.X_mo_330176

open OMA.X_mo_330176 in
theorem OMA.solution : type_of% @OMA.S_mo_330176.main :=
  ⟨fun R _ _ => part1 R, X, top, inferInstance, inferInstance, infChain_X, fun R _ _ => no_homeo R⟩
