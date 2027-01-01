CC = gcc
CFLAGS = -std=c99 -Wall -Wextra -O3
HEADERS = ai.h board.h game.h main.h
SRC = main.c board.c game.c ai.c
ifeq ($(OS),Windows_NT)
TARGET = Gomoku.exe
else
TARGET = Gomoku
endif
all: $(TARGET)
$(TARGET): $(SRC) $(HEADERS)
	$(CC) $(CFLAGS) -o $@ $(SRC)
run: $(TARGET)
	./$(TARGET)
clean:
	-rm -f *.o $(TARGET) Gomoku
.PHONY: all run clean
