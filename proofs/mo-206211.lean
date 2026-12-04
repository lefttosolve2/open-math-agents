import OMAStatements.S_mo_206211

theorem OMA.solution : type_of% @OMA.S_mo_206211.main := by
      intros; first | decide | (interval_cases n <;> decide) | (interval_cases k <;> decide) | (interval_cases m <;> decide) | (interval_cases N <;> decide)
