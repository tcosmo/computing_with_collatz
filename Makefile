ROCQ ?= rocq
FLAGS := -Q . Collatz
.PHONY: all check clean

all: Proofs.vo

%.vo: %.v
	$(ROCQ) compile -q $(FLAGS) $<

Statement.vo: Constants.vo
Proofs.vo: Statement.vo Constants.vo

check: all
	python3 gen.py --check
	$(ROCQ) check -silent -bytecode-compiler yes $(FLAGS) Collatz.Proofs
	@echo "Rocq checked Collatz.Proofs and its dependencies."

clean:
	@for file in *.vo *.vos *.vok *.glob .*.aux .lia.cache .nia.cache; do \
	  if test -f "$$file"; then rm -- "$$file"; fi; \
	done
