A := $(shell ls)
all: b.o
	gcc -o $@ $<
ifdef X
endif
