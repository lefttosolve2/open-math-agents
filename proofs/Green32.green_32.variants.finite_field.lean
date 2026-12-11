import FormalConjectures.GreensOpenProblems.«32»

open Module Finset Submodule LinearMap

theorem OMA.solution : type_of% @Green32.green_32.variants.finite_field := by
  filter_upwards [Filter.eventually_ge_atTop 2048] with n hn A hA
  obtain ⟨k, m, rfl, H⟩ : ∃ k m, n = k + m ∧ m ≤ k + 20 ∧ k + 18 ≤ m :=
    ⟨n / 2 - 9, n - (n / 2 - 9), by omega⟩
  have hsqrt : √(2 ^ (k + m) : ℝ) ≤ 2 ^ (k + 10) := Real.sqrt_le_iff.2
    ⟨by positivity, by rw [← pow_mul]; gcongr; norm_num; omega⟩
  let hd := funLeft (ZMod 2) (ZMod 2) (Fin.castAdd (n := k) m)
  let tl := funLeft (ZMod 2) (ZMod 2) (Fin.natAdd (m := m) k)
  obtain ⟨y, -, hy⟩ := exists_card_fiber_le_of_card_le_mul (f := hd) univ_nonempty
    (by simpa [pow_add] using (hA ▸ Nat.floor_le_of_le (by exact_mod_cast hsqrt) : #A ≤ 2 ^ (k + 10)))
  obtain ⟨f, hf, hker⟩ := (span (ZMod 2) (image tl {x ∈ A | hd x = y} : Set (𝔽₂ m))).exists_le_ker_of_lt_top
    (lt_top_of_finrank_lt_finrank ((finrank_span_finset_le_card _).trans_lt ((card_image_le.trans hy).trans_lt (by simp; omega))))
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 hf
  let P := hd.prod (f ∘ₗ tl)
  let v := Fin.append y z
  have hv : P v = (y, f z) :=
    Prod.ext (by ext; simp [P, hd, v]) (congrArg f (by ext; simp [tl, v]))
  refine ⟨P.ker, v, (Nat.floor_le_of_le (n := 2 ^ 7 * 2 ^ (k + 10)) ?_).trans ?_, fun w hw => ?_⟩
  · push_cast
    gcongr; norm_num
  · rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, ← pow_add]
    have := And.intro P.finrank_range_add_finrank_ker P.range.finrank_le
    simp at this
    change _ ≤ 2 ^ finrank (ZMod 2) P.ker
    gcongr <;> omega
  · have ⟨h₁, h₂⟩ := Prod.ext_iff.1 (by simp [hv] : P (v + w) = (y, f z))
    exact hz (h₂.symm.trans (hker (subset_span (mem_image_of_mem tl (mem_filter.2 ⟨hw, h₁⟩)))))
