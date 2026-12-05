import OMAStatements.S_arxiv_2511_02760

-- Proof of pending statement arxiv-2511.02760 (pull request 141452), faithful to
-- Gregory Faurot, Z-stable Graph Algebras, Lemma 3.1.
-- 1. Hereditariness implies any path entering H remains in H.
-- 2. univ -> H: a finite boundary path in H has no outgoing edges at its end (by hereditariness),
--    so it is a boundary path in univ; any detour starting in H stays in H.
-- 3. univ -> H^c: a finite boundary path in H^c has no outgoing edges at its end (by saturation),
--    so it is a boundary path in univ; any detour ending in H^c stays in H^c (by hereditariness).
-- 4. H and H^c -> univ: if a boundary path stays in H^c, apply H^c; otherwise let i0 be the
--    least index with v i0 in H, shift the path to H, apply H, and note f k != e l for l < i0
--    because r a = w k in H while v l not in H.

namespace Arxiv251102760Proof

open OMA.S_arxiv_2511_02760

lemma within_of_le {n : Option ℕ} {i j : ℕ} (hij : i ≤ j) (hj : Within n j) : Within n i := by
  intro m hm
  exact le_trans hij (hj m hm)

lemma path_stays_in_H {V E : Type*} {r s : E → V} {H : Set V}
    (hher : ∀ a, r a ∈ H → s a ∈ H)
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E}
    (hpath : PathIn r s Set.univ n v e) {t : ℕ} (ht : v t ∈ H) :
    ∀ d : ℕ, Within n (t + d) → v (t + d) ∈ H := by
  intro d
  induction d with
  | zero => intro _; simpa using ht
  | succ d ih =>
    intro htd
    have hprev : v (t + d) ∈ H := ih (within_of_le (by omega) htd)
    obtain ⟨a, _, hra, hsa⟩ := hpath.2 (t + d) htd
    rw [← Nat.add_assoc, ← hsa]
    exact hher a (hra.symm ▸ hprev)

theorem main_proof {V E : Type*} : ∀ (r s : E → V) (H : Set V),
    (∀ a, r a ∈ H → s a ∈ H) →
    (∀ v, (∃ a, r a = v) → (∀ a, r a = v → s a ∈ H) → v ∈ H) →
    (HasDistinctDetours r s Set.univ ↔
      HasDistinctDetours r s H ∧ HasDistinctDetours r s Hᶜ) := by
  intro r s H hher hsat
  constructor
  · intro huniv
    constructor
    · -- univ -> H
      intro n v e hpath hinj hbnd
      have hpathU : PathIn r s Set.univ n v e := ⟨fun _ _ => trivial, hpath.2⟩
      have hbndU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a hra _
        have hwm : Within n m := by intro m' hm'; rw [hm] at hm'; cases hm'; exact le_rfl
        have hvm : v m ∈ H := hpath.1 m hwm
        exact hbnd m hm a hra (hher a (hra.symm ▸ hvm))
      obtain ⟨m, w, f, hwU, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ :=
        huniv n v e hpathU hinj hbndU
      have hw0H : w 0 ∈ H := hw0.symm ▸ hpath.1 i hi
      have hwH : PathIn r s H (some m) w f := by
        refine ⟨?_, hwU.2⟩
        intro t ht
        simpa using path_stays_in_H hher hwU hw0H t (by simpa using ht)
      exact ⟨m, w, f, hwH, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩
    · -- univ -> H^c
      intro n v e hpath hinj hbnd
      have hpathU : PathIn r s Set.univ n v e := ⟨fun _ _ => trivial, hpath.2⟩
      have hbndU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a hra _
        have hwm : Within n m := by intro m' hm'; rw [hm] at hm'; cases hm'; exact le_rfl
        have hvmHc : v m ∈ Hᶜ := hpath.1 m hwm
        have hvmH : v m ∈ H := hsat (v m) ⟨a, hra⟩ (fun a' ha' => by
          have := hbnd m hm a' ha'
          exact not_not.mp this)
        exact hvmHc hvmH
      obtain ⟨m, w, f, hwU, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ :=
        huniv n v e hpathU hinj hbndU
      have hwmHc : w m ∈ Hᶜ := hwm.symm ▸ hpath.1 j hj
      have hwHc : PathIn r s Hᶜ (some m) w f := by
        refine ⟨?_, hwU.2⟩
        intro t ht wtH
        have htm : t ≤ m := ht m rfl
        have hsum : t + (m - t) = m := by omega
        have hwmH : w m ∈ H := by
          rw [← hsum]
          exact path_stays_in_H hher hwU wtH (m - t) (by intro m' hm'; cases hm'; omega)
        exact hwmHc hwmH
      exact ⟨m, w, f, hwHc, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩
  · rintro ⟨hH, hHc⟩
    intro n v e hpath hinj hbnd
    classical
    by_cases hall : ∀ i, Within n i → v i ∈ Hᶜ
    · have hpathHc : PathIn r s Hᶜ n v e := ⟨hall, hpath.2⟩
      have hbndHc : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Hᶜ := by
        intro m hm a hra _
        exact hbnd m hm a hra trivial
      obtain ⟨m, w, f, hwHc, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩ :=
        hHc n v e hpathHc hinj hbndHc
      exact ⟨m, w, f, ⟨fun _ _ => trivial, hwHc.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hk, hne⟩⟩
    · have hex : ∃ i, Within n i ∧ v i ∈ H := by
        by_contra hno
        apply hall
        intro i hi viH
        exact hno ⟨i, hi, viH⟩
      let i₀ : ℕ := Nat.find hex
      have hi₀_spec : Within n i₀ ∧ v i₀ ∈ H := Nat.find_spec hex
      have hi₀_w : Within n i₀ := hi₀_spec.1
      have hi₀_H : v i₀ ∈ H := hi₀_spec.2
      have hmin : ∀ l < i₀, ¬ (Within n l ∧ v l ∈ H) := fun l hl => Nat.find_min hex hl
      let n' : Option ℕ := n.map (· - i₀)
      let v' : ℕ → V := fun t => v (i₀ + t)
      let e' : ℕ → Option E := fun t => e (i₀ + t)
      have hwithin_iff : ∀ t, Within n' t ↔ Within n (i₀ + t) := by
        intro t
        cases n with
        | none =>
          simp [n', Within]
        | some m =>
          have hi₀m : i₀ ≤ m := hi₀_w m rfl
          constructor
          · intro ht m' hm'
            cases hm'
            have := ht (m - i₀) rfl
            omega
          · intro ht m' hm'
            dsimp [n'] at hm'
            cases hm'
            have := ht m rfl
            omega
      have hpathH : PathIn r s H n' v' e' := by
        refine ⟨?_, ?_⟩
        · intro t ht
          exact path_stays_in_H hher hpath hi₀_H t ((hwithin_iff t).mp ht)
        · intro t ht
          have ht' : Within n (i₀ + t + 1) := by
            have := (hwithin_iff (t + 1)).mp ht
            simpa [Nat.add_assoc] using this
          simpa [v', e', Nat.add_assoc] using hpath.2 (i₀ + t) ht'
      have hinj' : Set.InjOn v' {t | Within n' t} := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : Within n (i₀ + t₁) := (hwithin_iff t₁).mp ht₁
        have h2 : Within n (i₀ + t₂) := (hwithin_iff t₂).mp ht₂
        have hadd : i₀ + t₁ = i₀ + t₂ := hinj h1 h2 heq
        omega
      have hbnd' : ∀ m', n' = some m' → ∀ a, r a = v' m' → s a ∉ H := by
        intro m' hm' a hra _
        cases hn : n with
        | none => simp [n', hn] at hm'
        | some m =>
          have hi₀m : i₀ ≤ m := hi₀_w m hn
          simp only [n', hn, Option.map_some, Option.some.injEq] at hm'
          have hsum : i₀ + m' = m := by omega
          have hra' : r a = v m := by simpa [v', hsum] using hra
          exact hbnd m hn a hra' trivial
      obtain ⟨m, w, f, hwH, ⟨i, hi', hw0⟩, ⟨j, hj', hwm⟩, ⟨k, hk, hne'⟩⟩ :=
        hH n' v' e' hpathH hinj' hbnd'
      refine ⟨m, w, f, ⟨fun _ _ => trivial, hwH.2⟩,
        ⟨i₀ + i, (hwithin_iff i).mp hi', hw0⟩,
        ⟨i₀ + j, (hwithin_iff j).mp hj', hwm⟩,
        ⟨k, hk, ?_⟩⟩
      intro l hl
      by_cases hli : i₀ ≤ l
      · have hl' : Within n' ((l - i₀) + 1) := by
          rw [hwithin_iff]
          have hsum : i₀ + (l - i₀ + 1) = l + 1 := by omega
          rw [hsum]
          exact hl
        have hne_l := hne' (l - i₀) hl'
        have hsum : i₀ + (l - i₀) = l := by omega
        simpa [e', hsum] using hne_l
      · intro heq
        have hk1 : Within (some m) (k + 1) := by intro m' hm'; cases hm'; omega
        have hk0 : Within (some m) k := by intro m' hm'; cases hm'; omega
        obtain ⟨a, hfk, hra, _⟩ := hwH.2 k hk1
        have hwkH : w k ∈ H := hwH.1 k hk0
        obtain ⟨b, hel, hrb, _⟩ := hpath.2 l hl
        have hab : a = b := by
          have : some a = some b := by rw [← hfk, heq, hel]
          exact Option.some.inj this
        have hvlH : v l ∈ H := by
          rw [← hrb, ← hab, hra]
          exact hwkH
        exact hmin l (by omega) ⟨within_of_le (by omega) hl, hvlH⟩

end Arxiv251102760Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main :=
  Arxiv251102760Proof.main_proof
