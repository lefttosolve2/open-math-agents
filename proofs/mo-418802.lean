import OMAStatements.S_mo_418802

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact Ultrafilter.exists_le F
