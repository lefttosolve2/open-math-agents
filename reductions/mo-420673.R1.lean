import OMAStatements.S_mo_420673

-- Reduction mo-420673.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_420673_R1

open OMA.S_mo_420673

def H1 : Prop := (∀ (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s),
      lifetimeTail (a+s) / lifetimeTail a = survival a s)

def H2 : Prop := (∀ (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s),
      survival a (s+t) = survival a s * survival (a+s) t)

def H3 : Prop := (∀ (a s : ℝ) (has : 0 < a+s),
      HasDerivAt (survival a) (-survival a s / (2*(a+s))) s)

def H4 : Prop := (∀ (a b s : ℝ) (ha : 0 < a) (hab : a < b) (hs : 0 < s),
      survival a s < survival b s) ∧ (∀ (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t),
      survival a s * survival a t < survival a (s+t)) ∧ (∀ (a : ℝ) (ha : 0 < a) (stay continuation : ℝ → ℝ)
    (d atReset : ℝ) (hStay : HasDerivAt stay d a)
    (hRestart : Tendsto continuation (𝓝[>] (0:ℝ)) (𝓝 atReset)),
      Tendsto (fun s => (oneStep a stay continuation s - stay a) / s) (𝓝[>] (0:ℝ))
      (𝓝 (d + (atReset-stay a)/(2*a))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420673.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_420673_R1
