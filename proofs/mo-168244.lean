import OMAStatements.S_mo_168244
import Mathlib

open OMA.S_mo_168244

/-!
Shorter proof of the frame characterization previously formalized by @xor2k.
Use paths of exact length. The singleton instance of SB supplies a two-way
edge from any world with a distinct successor, so no descent induction is needed.
-/

private def reach {W : Type*} (R : W → W → Prop) (w : W) : ℕ → Set W
  | 0 => {w}
  | n + 1 => {v | R w v ∧ ∃ u ∈ reach R w n, R v u}

private noncomputable def depth {W : Type*} (R : W → W → Prop) (w v : W) : ℕ :=
  sInf {n | v ∈ reach R w n}

private theorem depth_zero {W : Type*} {R : W → W → Prop} {w v : W}
    (hv : ∃ n, v ∈ reach R w n) (hd : depth R w v = 0) : v = w := by
  have hm : v ∈ reach R w (depth R w v) := Nat.sInf_mem hv
  simpa [hd, reach] using hm

private theorem step_down {W : Type*} {R : W → W → Prop} {w v : W} {n : ℕ}
    (hv : ∃ k, v ∈ reach R w k) (hd : depth R w v = n + 1) :
    ∃ u, R v u ∧ depth R w u = n := by
  have hm : v ∈ reach R w (depth R w v) := Nat.sInf_mem hv
  rw [hd] at hm
  obtain ⟨hwv, u, hu, hvu⟩ := hm
  refine ⟨u, hvu, (Nat.sInf_le hu).antisymm (le_of_not_gt ?_)⟩
  intro h
  change depth R w u < n at h
  have hue : ∃ k, u ∈ reach R w k := ⟨n, hu⟩
  have hu' : u ∈ reach R w (depth R w u) := Nat.sInf_mem hue
  have hv' : v ∈ reach R w (depth R w u + 1) := ⟨hwv, u, hu', hvu⟩
  have hle : depth R w v ≤ depth R w u + 1 := Nat.sInf_le hv'
  omega

theorem OMA.solution : type_of% @OMA.S_mo_168244.main := by
  intro W R
  constructor
  · rintro ⟨ht, hs, hm⟩ w v
    have refl (x : W) : R x x := ht {y | R x y} x fun _ hy => hy
    refine ⟨fun hwv => ?_, fun h => h ▸ refl w⟩
    by_contra hne
    have reachable : ∀ x, R w x → ∃ n, x ∈ reach R w n := by
      refine hs {x | ∃ n, x ∈ reach R w n} w ?_ ⟨0, rfl⟩
      rintro x hx ⟨u, hxu, n, hn⟩
      exact ⟨n + 1, hx, u, hn, hxu⟩
    obtain ⟨t, hwt, hall⟩ := hm {x | Even (depth R w x)} w (by
      intro x hx
      rcases Nat.even_or_odd (depth R w x) with he | ⟨k, hk⟩
      · exact ⟨x, refl x, he⟩
      · obtain ⟨u, hxu, hu⟩ := step_down (reachable x hx) (n := 2 * k) (by omega)
        refine ⟨u, hxu, ?_⟩
        change Even (depth R w u)
        rw [hu]
        exact even_two_mul k)
    have ht_even : Even (depth R w t) := hall t (refl t)
    by_cases hz : depth R w t = 0
    · have htw := depth_zero (reachable t hwt) hz
      subst t
      have hback : ∃ x, R w x ∧ R x w ∧ x ≠ w := by
        by_contra h
        apply hne
        exact hs {w} w (by
          rintro x hx ⟨y, hxy, rfl⟩
          by_contra hne'
          exact h ⟨x, hx, hxy, hne'⟩) rfl v hwv
      obtain ⟨x, hwx, hxw, hxne⟩ := hback
      have hx : x ∈ reach R w 1 := ⟨hwx, w, rfl, hxw⟩
      have hlow : depth R w x ≠ 0 := fun h => hxne (depth_zero ⟨1, hx⟩ h)
      have hhigh : depth R w x ≤ 1 := Nat.sInf_le hx
      have he : Even (depth R w x) := hall x hwx
      rw [show depth R w x = 1 by omega] at he
      norm_num at he
    · obtain ⟨u, htu, hu⟩ := step_down (reachable t hwt)
        (n := depth R w t - 1) (by omega)
      obtain ⟨j, hj⟩ := ht_even
      obtain ⟨k, hk⟩ : Even (depth R w u) := hall u htu
      omega
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro P w hw
      exact hw w ((h w w).2 rfl)
    · intro P w _ hw v hv
      rwa [(h w v).1 hv]
    · intro P w hw
      have hww := (h w w).2 rfl
      obtain ⟨x, hx, hp⟩ := hw w hww
      refine ⟨w, hww, ?_⟩
      intro v hv
      rwa [(h w v).1 hv, ← (h w x).1 hx]
