module

public import Simon.Transfer

@[expose] public section

namespace Simon

/-- Theorem 1.1. The same Morley sequence type over a countable model
occurs for a family of pairwise incompatible coheirs indexed by all
subsets of Cantor space. -/
theorem incompatible_invariant_types : MainResult := main_of_trace construction

end Simon
