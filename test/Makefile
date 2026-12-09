# Configuration
OCAMLC=ocamlc
PYTHON=python3
ROCQ=$(ROCQBIN)rocq
INCLUDE=-I .. -R .. RelationExtraction

##############################################################################
# usage:
# make          launch the tests
# make clean    clean temp files
##############################################################################

ROCQ_TESTS=pc12.v coqextrcommand.v
TESTS=add.v imp.v fibo.v so.v odd.v tuples.v vect.v extrcommand.v
ML_TESTS=$(subst .v,.ml,$(TESTS))
ML_TESTS_OBJ=$(subst .v,.cmo,$(TESTS))

all: $(ML_TESTS) test rocq_test

%.ml: %.v
	$(ROCQ) c $(INCLUDE) $< >$@

%.cmo: %.ml
	$(OCAMLC) -c $<

tester.cmo: tester.ml $(ML_TESTS_OBJ)
	$(OCAMLC) -c $<

tester: $(ML_TESTS_OBJ) tester.cmo
	$(OCAMLC) -o $@ $^

.PHONY: clean test ROCQ_test

test: tester
	./tester

rocq_test:
	$(PYTHON) test_coq_files.py "$(ROCQ)" $(ROCQ_TESTS)

clean:
	rm -f $(ML_TESTS) *.cmo *.cmi *.vo *.vos *.vok *.glob *.aux tester

install:
