import OMAStatements.S_mo_246898

open OMA.S_mo_246898

namespace OrbitCounter

def E : M := !![0, 1; 0, 0]
def H : M := !![1, 0; 0, -1]
def F : M := !![0, 0; 1, 0]

lemma nilE : IsNilpotent E := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

lemma posTriple : triple E H F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | change Matrix.trace _ = 0
      norm_num [E, H, F, Matrix.trace_fin_two, Matrix.of_apply]
    | apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [br, E, H, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]

lemma negTriple : triple (-E) H (-F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | change Matrix.trace _ = 0
      norm_num [E, H, F, Matrix.trace_fin_two, Matrix.of_apply, Matrix.neg_apply]
    | apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [br, E, H, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]

lemma singular (t : M) (ht : t ∈ sl) (hc : E * t = t * E) : t.det = 0 := by
  change t.trace = 0 at ht
  rw [Matrix.trace_fin_two] at ht
  have h0 := congrArg (fun x : M => x 0 0) hc
  have h1 := congrArg (fun x : M => x 0 1) hc
  norm_num [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h0 h1
  have h00 : t 0 0 = 0 := by linarith
  rw [Matrix.det_fin_two, h00, h0]
  ring

lemma wholeMin (e : M) (he : e ∈ sl)
    (hc : ∀ t ∈ sl, e * t = t * e → t.det = 0) : minimal e sl := by
  refine ⟨Or.inl rfl, he, ?_⟩
  intro K hK hek _
  rcases hK with rfl | ⟨t, ht, hd, rfl⟩
  · exact fun _ hx => hx
  · exact False.elim (hd (hc t ht hek.2))

end OrbitCounter

open OrbitCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246898.main) := by
  intro claim
  have m₁ := wholeMin E posTriple.1 singular
  have m₂ : minimal (-E) sl := by
    apply wholeMin _ negTriple.1
    intro t ht hc
    apply singular t ht
    simpa only [neg_mul, mul_neg, neg_inj] using hc
  obtain ⟨g, hd, hc⟩ := claim E H F (-E) H (-F) nilE nilE.neg posTriple negTriple
    ⟨sl, m₁, m₂⟩ rfl
  have h0 := congrArg (fun x : M => x 0 0) hc
  have h1 := congrArg (fun x : M => x 0 1) hc
  norm_num [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.neg_apply] at h0 h1
  have hz : g 1 0 = 0 := by linarith
  have ha : g 0 0 = -(g 1 1) := by linarith
  rw [Matrix.det_fin_two, hz, ha] at hd
  nlinarith [sq_nonneg (g 1 1)]
