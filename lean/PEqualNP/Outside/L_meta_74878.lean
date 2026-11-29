import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_74878
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 17]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080739 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_74878

theorem PEqualNP.Outside.L_meta_74878 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080739 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_74878.checked
