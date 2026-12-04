import OMAStatements.S_arxiv_2511_02760
import Mathlib

namespace OMA.P_arxiv_2511_02760

open OMA.S_arxiv_2511_02760

theorem within_mono {n : Option ℕ} {i j : ℕ} (h : Within n j) (hij : i ≤ j) : Within n i :=
  fun m hm => le_trans hij (h m hm)

theorem within_some {m i : ℕ} : Within (some m) i ↔ i ≤ m :=
  ⟨fun h => h m rfl, fun h m' hm' => by cases hm'; exact h⟩

theorem within_tail {n : Option ℕ} {i₀ : ℕ} (h : Within n i₀) (t : ℕ) :
    Within (n.map (fun m => m - i₀)) t ↔ Within n (i₀ + t) := by
  cases n with
  | none => simp [Within]
  | some m =>
    have hle : i₀ ≤ m := h m rfl
    rw [Option.map_some, within_some, within_some]
    omega

theorem fwd {V E : Type*} (r s : E → V) (H : Set V) (hered : ∀ a, r a ∈ H → s a ∈ H)
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E} (hP : PathIn r s Set.univ n v e)
    (i₀ : ℕ) (h0 : v i₀ ∈ H) : ∀ t, Within n (i₀ + t) → v (i₀ + t) ∈ H := by
  intro t
  induction t with
  | zero =>
    intro _
    exact h0
  | succ t ih =>
    intro hW
    obtain ⟨a, -, hra, hsa⟩ := hP.2 (i₀ + t) hW
    have hprev : v (i₀ + t) ∈ H := ih (within_mono hW (Nat.le_succ _))
    have hsH : s a ∈ H := hered a (by rw [hra]; exact hprev)
    rw [hsa] at hsH
    exact hsH

theorem fwd' {V E : Type*} (r s : E → V) (H : Set V) (hered : ∀ a, r a ∈ H → s a ∈ H)
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E} (hP : PathIn r s Set.univ n v e)
    {l l' : ℕ} (hll : l ≤ l') (hW : Within n l') (hl : v l ∈ H) : v l' ∈ H := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hll
  exact fwd r s H hered hP l hl t hW

theorem dir1 {V E : Type*} (r s : E → V) (H : Set V) (hered : ∀ a, r a ∈ H → s a ∈ H)
    (h : HasDistinctDetours r s Set.univ) : HasDistinctDetours r s H := by
  intro n v e hP hinj hmax
  have hPu : PathIn r s Set.univ n v e := ⟨fun _ _ => trivial, hP.2⟩
  have hmaxu : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Set.univ := by
    intro m hn a ha
    exfalso
    have hW : Within n m := by
      rw [hn]
      exact within_some.mpr le_rfl
    have hvm : v m ∈ H := hP.1 m hW
    exact hmax m hn a ha (hered a (by rw [ha]; exact hvm))
  obtain ⟨m₁, w, f, hW, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ := h n v e hPu hinj hmaxu
  refine ⟨m₁, w, f, ⟨?_, hW.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩
  intro l hl
  have h0 : w 0 ∈ H := by
    rw [hw0]
    exact hP.1 i hi
  exact fwd' r s H hered hW (Nat.zero_le l) hl h0

theorem dir2 {V E : Type*} (r s : E → V) (H : Set V) (hered : ∀ a, r a ∈ H → s a ∈ H)
    (sat : ∀ v, (∃ a, r a = v) → (∀ a, r a = v → s a ∈ H) → v ∈ H)
    (h : HasDistinctDetours r s Set.univ) : HasDistinctDetours r s Hᶜ := by
  intro n v e hP hinj hmax
  have hPu : PathIn r s Set.univ n v e := ⟨fun _ _ => trivial, hP.2⟩
  have hmaxu : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Set.univ := by
    intro m hn a ha
    exfalso
    have hW : Within n m := by
      rw [hn]
      exact within_some.mpr le_rfl
    have hvm : v m ∈ Hᶜ := hP.1 m hW
    apply hvm
    apply sat (v m) ⟨a, ha⟩
    intro a' ha'
    by_contra hc
    exact hmax m hn a' ha' hc
  obtain ⟨m₁, w, f, hW, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ := h n v e hPu hinj hmaxu
  refine ⟨m₁, w, f, ⟨?_, hW.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩
  intro l hl hlH
  have hm : w m₁ ∈ H :=
    fwd' r s H hered hW (within_some.mp hl) (within_some.mpr le_rfl) hlH
  have hmc : w m₁ ∈ Hᶜ := by
    rw [hwm]
    exact hP.1 j hj
  exact hmc hm

theorem dir3 {V E : Type*} (r s : E → V) (H : Set V) (hered : ∀ a, r a ∈ H → s a ∈ H)
    (hH : HasDistinctDetours r s H) (hC : HasDistinctDetours r s Hᶜ) :
    HasDistinctDetours r s Set.univ := by
  classical
  intro n v e hP hinj hmax
  by_cases hall : ∀ i, Within n i → v i ∈ Hᶜ
  · obtain ⟨m₁, w, f, hW, h1, h2, h3⟩ := hC n v e ⟨hall, hP.2⟩ hinj
      (fun m hn a ha => absurd (Set.mem_univ _) (hmax m hn a ha))
    exact ⟨m₁, w, f, ⟨fun _ _ => trivial, hW.2⟩, h1, h2, h3⟩
  · have hex : ∃ i, Within n i ∧ v i ∈ H := by
      by_contra hc
      apply hall
      intro i hi hiH
      exact hc ⟨i, hi, hiH⟩
    obtain ⟨i₀, ⟨hWi₀, hvi₀⟩, hmin⟩ :
        ∃ i₀, (Within n i₀ ∧ v i₀ ∈ H) ∧ ∀ l, l < i₀ → ¬ (Within n l ∧ v l ∈ H) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
    have hPt : PathIn r s H (n.map (fun m => m - i₀)) (fun t => v (i₀ + t))
        (fun t => e (i₀ + t)) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        exact fwd r s H hered hP i₀ hvi₀ t ((within_tail hWi₀ t).mp ht)
      · intro t ht
        exact hP.2 (i₀ + t) ((within_tail hWi₀ (t + 1)).mp ht)
    have hinjt : Set.InjOn (fun t => v (i₀ + t))
        {t | Within (n.map (fun m => m - i₀)) t} := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h12 : i₀ + t₁ = i₀ + t₂ :=
        hinj ((within_tail hWi₀ t₁).mp ht₁) ((within_tail hWi₀ t₂).mp ht₂) heq
      omega
    have hmaxt : ∀ m', n.map (fun m => m - i₀) = some m' →
        ∀ a, r a = v (i₀ + m') → s a ∉ H := by
      intro m' hn' a ha
      exfalso
      cases n with
      | none => simp at hn'
      | some m =>
        simp only [Option.map_some, Option.some.injEq] at hn'
        have hle : i₀ ≤ m := hWi₀ m rfl
        have hm : i₀ + m' = m := by omega
        rw [hm] at ha
        exact hmax m rfl a ha (Set.mem_univ _)
    obtain ⟨m₁, w, f, hW, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ :=
      hH _ _ _ hPt hinjt hmaxt
    refine ⟨m₁, w, f, ⟨fun _ _ => trivial, hW.2⟩,
      ⟨i₀ + i, (within_tail hWi₀ i).mp hi, hw0⟩,
      ⟨i₀ + j, (within_tail hWi₀ j).mp hj, hwm⟩, ⟨k, hk, ?_⟩⟩
    intro l hl heq
    by_cases hle : i₀ ≤ l
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hne t ((within_tail hWi₀ (t + 1)).mpr hl) heq
    · have hlt : l < i₀ := not_le.mp hle
      obtain ⟨a, hea, hra, -⟩ := hP.2 l hl
      obtain ⟨b, hfb, hrb, -⟩ := hW.2 k (within_some.mpr hk)
      have hwk : w k ∈ H := hW.1 k (within_some.mpr hk.le)
      rw [hea, hfb] at heq
      have hab : b = a := Option.some.inj heq
      apply hmin l hlt
      refine ⟨within_mono hl (Nat.le_succ l), ?_⟩
      rw [← hra, ← hab, hrb]
      exact hwk

end OMA.P_arxiv_2511_02760

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  intro V E r s H hered sat
  exact ⟨fun h => ⟨OMA.P_arxiv_2511_02760.dir1 r s H hered h,
      OMA.P_arxiv_2511_02760.dir2 r s H hered sat h⟩,
    fun ⟨hH, hC⟩ => OMA.P_arxiv_2511_02760.dir3 r s H hered hH hC⟩
